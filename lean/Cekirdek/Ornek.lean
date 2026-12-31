import Init

namespace Kafes.Toy

def decode (code state input secret : Nat) : Nat × Nat :=
  let index := state * 4 + input * 2 + secret
  ((code >>> (2 * index)) % 2, (code >>> (2 * index + 1)) % 2)

def statePairs : List (Nat × Nat) := [(0, 0), (0, 1), (1, 0), (1, 1)]

def closed (code : Nat) (relation : List (Nat × Nat)) : Bool :=
  relation.all fun (left, right) =>
    [0, 1].all fun input =>
      [0, 1].all fun secretLeft =>
        [0, 1].all fun secretRight =>
          let (nextLeft, outputLeft) := decode code left input secretLeft
          let (nextRight, outputRight) := decode code right input secretRight
          outputLeft == outputRight && relation.contains (nextLeft, nextRight)

def safe (code : Nat) : Bool :=
  (List.range 16).any fun mask =>
    let relation := (List.range 4).filterMap fun index =>
      if (mask >>> index) % 2 = 1 then statePairs[index]? else none
    relation.contains (0, 0) && closed code relation

def trace (code state : Nat) : List Nat → List Nat → Nat × List Nat
  | input :: moreInput, secret :: moreSecret =>
    let (next, output) := decode code state input secret
    let (lastState, moreOutput) := trace code next moreInput moreSecret
    (lastState, output :: moreOutput)
  | _, _ => (state, [])

theorem old_safe : safe 43710 = true := by decide +kernel
theorem new_safe : safe 17930 = true := by decide +kernel

theorem live_transition_leaks :
    (trace 43710 0 [0] [0]).2 = (trace 43710 0 [0] [1]).2 ∧
      (trace 17930 (trace 43710 0 [0] [0]).1 [0] [0]).2 ≠
        (trace 17930 (trace 43710 0 [0] [1]).1 [0] [1]).2 := by
  decide +kernel

end Kafes.Toy
