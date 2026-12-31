import Lean
import Cekirdek.Oturum

namespace Kafes.Executable

open Lean Finite

abbrev Session := Kafes.Session.Live

def response (entries : List (String × Json)) : Json := Json.mkObj entries

def errorResponse (reason : String) : Json :=
  response [("accepted", false), ("error", reason)]

def fieldNat (request : Json) (name : String) : Except String Nat := do
  let value ← request.getObjVal? name
  value.getNat?

def optionalNat (request : Json) (name : String) : Except String (Option Nat) :=
  match request.getObjVal? name with
  | .ok value => value.getNat?.map some
  | .error _ => .ok none

def programCode (request : Json) : Except String Nat := do
  let code ← fieldNat request "program"
  if code < 65536 then return code
  throw "program must be a 16-bit table"

def fieldBit (request : Json) (name : String) : Except String Bool := do
  let value ← fieldNat request name
  if value < 2 then return value == 1
  throw s!"{name} must be 0 or 1"

def migrationCode (request : Json) : Except String Nat := do
  let code ← fieldNat request "migration"
  if code < 4 then return code
  throw "migration must encode two bits (0..3)"

def acceptsChecker (request : Json) : Bool :=
  match request.getObjVal? "checker" with
  | .error _ => true
  | .ok (.str "fixed") => true
  | .ok _ => false

def render : Kafes.Session.Reply → Json
  | .inspection safe =>
      response [("action", "inspect"), ("safe", safe)]
  | .started accepted certificate =>
      if accepted then
        match certificate with
        | some mask => response [("action", "start"), ("accepted", true),
            ("certificate", toJson mask)]
        | none => response [("action", "start"), ("accepted", true)]
      else response [("action", "start"), ("accepted", false)]
  | .updated accepted certificate reason =>
      if accepted then
        match certificate with
        | some mask => response [("action", "update"), ("accepted", true),
            ("certificate", toJson mask)]
        | none => response [("action", "update"), ("accepted", true)]
      else response [("action", "update"), ("accepted", false),
        ("reason", reason)]
  | .output value =>
      response [("action", "step"),
        ("output", toJson (if value then (1 : Nat) else 0))]
  | .failure reason => errorResponse reason

def handleCore (session : Option Session) (command : Kafes.Session.Command)
    (hidden : Bool) : Option Session × Json :=
  let (nextSession, reply) := Kafes.Session.apply session command hidden
  (nextSession, render reply)

theorem handleCore_related (left right : Option Session)
    (paired : Kafes.Session.Related left right)
    (command : Kafes.Session.Command) (hiddenLeft hiddenRight : Bool) :
    (handleCore left command hiddenLeft).2 =
      (handleCore right command hiddenRight).2 ∧
    Kafes.Session.Related (handleCore left command hiddenLeft).1
      (handleCore right command hiddenRight).1 := by
  obtain ⟨sameReply, nextRelated⟩ :=
    Kafes.Session.apply_related left right paired command hiddenLeft hiddenRight
  exact ⟨congrArg render sameReply, nextRelated⟩

def inspect (session : Option Session) (request : Json) : Option Session × Json :=
  match programCode request with
  | .error message => (session, errorResponse message)
  | .ok code => handleCore session (.inspect code) false

def start (session : Option Session) (request : Json) : Option Session × Json :=
  let parsed : Except String (Nat × Option Nat) := do
    let code ← programCode request
    let mask ← optionalNat request "certificate"
    return (code, mask)
  match parsed with
  | .error message => (session, errorResponse message)
  | .ok (code, optionalMask) =>
    handleCore session (.start code optionalMask) false

def update (session : Option Session) (request : Json) : Option Session × Json :=
  match session with
  | none => (none, errorResponse "start a session first")
  | some _ =>
    let parsed : Except String (Nat × Nat × Option Nat) := do
      let code ← programCode request
      let migration ← migrationCode request
      let mask ← optionalNat request "certificate"
      return (code, migration, mask)
    match parsed with
    | .error message => (session, errorResponse message)
    | .ok (code, migration, optionalMask) =>
      handleCore session
        (.update code migration optionalMask (acceptsChecker request)) false

def step (session : Option Session) (request : Json) : Option Session × Json :=
  match session with
  | none => (none, errorResponse "start a session first")
  | some _ =>
    let parsed : Except String (Bool × Bool) := do
      let input ← fieldBit request "public"
      let hidden ← fieldBit request "secret"
      return (input, hidden)
    match parsed with
    | .error message => (session, errorResponse message)
    | .ok (input, hidden) =>
      handleCore session (.step input) hidden

def handle (session : Option Session) (request : Json) : Option Session × Json :=
  match request.getObjValAs? String "action" with
  | .error message => (session, errorResponse message)
  | .ok action =>
    if action == "inspect" then inspect session request
    else if action == "start" then start session request
    else if action == "update" then update session request
    else if action == "step" then step session request
    else (session, errorResponse "unknown action")

end Kafes.Executable

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut session : Option Kafes.Executable.Session := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (nextSession, result) :=
      match Lean.Json.parse line with
      | .ok request => Kafes.Executable.handle session request
      | .error message => (session, Kafes.Executable.errorResponse message)
    session := nextSession
    output.putStrLn result.compress
    output.flush
