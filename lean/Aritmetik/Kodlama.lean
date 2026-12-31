import Aritmetik.Kuram
import Cekirdek.SayiLob

namespace Kafes.Aritmetik

open Kafes.Sayi (Tree)

private def tagged (tag : Nat) (body : Tree) : Tree :=
  .node (.leaf tag) body

mutual
def PRCode.toTree : PRCode → Tree
  | .zero arity => tagged 0 (.leaf arity)
  | .successor => .leaf 0
  | .projection arity index => tagged 1 (.node (.leaf arity) (.leaf index))
  | .composition outer inners arity =>
      tagged 2 (.node outer.toTree (.node inners.toTree (.leaf arity)))
  | .recursion base step arity =>
      tagged 3 (.node base.toTree (.node step.toTree (.leaf arity)))

def PRArgs.toTree : PRArgs → Tree
  | .nil => .leaf 0
  | .cons head tail => .node head.toTree tail.toTree
end

mutual
def PRCode.ofTree : Tree → Option PRCode
  | .leaf 0 => some .successor
  | .node (.leaf 0) (.leaf arity) => some (.zero arity)
  | .node (.leaf 1) (.node (.leaf arity) (.leaf index)) =>
      some (.projection arity index)
  | .node (.leaf 2) (.node outer (.node inners (.leaf arity))) =>
      match PRCode.ofTree outer, PRArgs.ofTree inners with
      | some outer, some inners => some (.composition outer inners arity)
      | _, _ => none
  | .node (.leaf 3) (.node base (.node step (.leaf arity))) =>
      match PRCode.ofTree base, PRCode.ofTree step with
      | some base, some step => some (.recursion base step arity)
      | _, _ => none
  | _ => none

def PRArgs.ofTree : Tree → Option PRArgs
  | .leaf 0 => some .nil
  | .node head tail =>
      match PRCode.ofTree head, PRArgs.ofTree tail with
      | some head, some tail => some (.cons head tail)
      | _, _ => none
  | _ => none
end

mutual
theorem PRCode.ofTree_toTree (function : PRCode) :
    PRCode.ofTree function.toTree = some function := by
  cases function with
  | zero arity => simp [PRCode.toTree, PRCode.ofTree, tagged]
  | successor => rfl
  | projection arity index => simp [PRCode.toTree, PRCode.ofTree, tagged]
  | composition outer inners arity =>
      simp [PRCode.toTree, PRCode.ofTree, tagged,
        PRCode.ofTree_toTree outer, PRArgs.ofTree_toTree inners]
  | recursion base step arity =>
      simp [PRCode.toTree, PRCode.ofTree, tagged,
        PRCode.ofTree_toTree base, PRCode.ofTree_toTree step]

theorem PRArgs.ofTree_toTree (arguments : PRArgs) :
    PRArgs.ofTree arguments.toTree = some arguments := by
  cases arguments with
  | nil => rfl
  | cons head tail =>
      simp [PRArgs.toTree, PRArgs.ofTree, PRCode.ofTree_toTree head,
        PRArgs.ofTree_toTree tail]
end

instance : Kafes.Sayi.Coded PRCode where
  toTree := PRCode.toTree
  ofTree := PRCode.ofTree
  back := PRCode.ofTree_toTree

instance : Kafes.Sayi.Coded PRArgs where
  toTree := PRArgs.toTree
  ofTree := PRArgs.ofTree
  back := PRArgs.ofTree_toTree

mutual
def Term.toTree : Term → Tree
  | .bound index => tagged 0 (.leaf index)
  | .zero => .leaf 0
  | .successor term => tagged 1 term.toTree
  | .add first second => tagged 2 (.node first.toTree second.toTree)
  | .multiply first second => tagged 3 (.node first.toTree second.toTree)
  | .call function arguments => tagged 4 (.node function.toTree arguments.toTree)

def TermArgs.toTree : TermArgs → Tree
  | .nil => .leaf 0
  | .cons head tail => .node head.toTree tail.toTree
end

mutual
def Term.ofTree : Tree → Option Term
  | .node (.leaf 0) (.leaf index) => some (.bound index)
  | .leaf 0 => some .zero
  | .node (.leaf 1) body => (Term.ofTree body).map .successor
  | .node (.leaf 2) (.node first second) =>
      match Term.ofTree first, Term.ofTree second with
      | some first, some second => some (.add first second)
      | _, _ => none
  | .node (.leaf 3) (.node first second) =>
      match Term.ofTree first, Term.ofTree second with
      | some first, some second => some (.multiply first second)
      | _, _ => none
  | .node (.leaf 4) (.node function arguments) =>
      match PRCode.ofTree function, TermArgs.ofTree arguments with
      | some function, some arguments => some (.call function arguments)
      | _, _ => none
  | _ => none

def TermArgs.ofTree : Tree → Option TermArgs
  | .leaf 0 => some .nil
  | .node head tail =>
      match Term.ofTree head, TermArgs.ofTree tail with
      | some head, some tail => some (.cons head tail)
      | _, _ => none
  | _ => none
end

mutual
theorem Term.ofTree_toTree (term : Term) :
    Term.ofTree term.toTree = some term := by
  cases term with
  | bound index => simp [Term.toTree, Term.ofTree, tagged]
  | zero => rfl
  | successor inner =>
      simp [Term.toTree, Term.ofTree, tagged, Term.ofTree_toTree inner]
  | add first second =>
      simp [Term.toTree, Term.ofTree, tagged,
        Term.ofTree_toTree first, Term.ofTree_toTree second]
  | multiply first second =>
      simp [Term.toTree, Term.ofTree, tagged,
        Term.ofTree_toTree first, Term.ofTree_toTree second]
  | call function arguments =>
      simp [Term.toTree, Term.ofTree, tagged, PRCode.ofTree_toTree function,
        TermArgs.ofTree_toTree arguments]

theorem TermArgs.ofTree_toTree (arguments : TermArgs) :
    TermArgs.ofTree arguments.toTree = some arguments := by
  cases arguments with
  | nil => rfl
  | cons head tail =>
      simp [TermArgs.toTree, TermArgs.ofTree, Term.ofTree_toTree head,
        TermArgs.ofTree_toTree tail]
end

instance : Kafes.Sayi.Coded Term where
  toTree := Term.toTree
  ofTree := Term.ofTree
  back := Term.ofTree_toTree

instance : Kafes.Sayi.Coded TermArgs where
  toTree := TermArgs.toTree
  ofTree := TermArgs.ofTree
  back := TermArgs.ofTree_toTree

def Formula.toTree : Formula → Tree
  | .equal first second => tagged 0 (.node first.toTree second.toTree)
  | .bottom => .leaf 0
  | .implies premise conclusion =>
      tagged 1 (.node premise.toTree conclusion.toTree)
  | .universal body => tagged 2 body.toTree

def Formula.ofTree : Tree → Option Formula
  | .node (.leaf 0) (.node first second) =>
      match Term.ofTree first, Term.ofTree second with
      | some first, some second => some (.equal first second)
      | _, _ => none
  | .leaf 0 => some .bottom
  | .node (.leaf 1) (.node premise conclusion) =>
      match Formula.ofTree premise, Formula.ofTree conclusion with
      | some premise, some conclusion => some (.implies premise conclusion)
      | _, _ => none
  | .node (.leaf 2) body => (Formula.ofTree body).map .universal
  | _ => none

theorem Formula.ofTree_toTree (formula : Formula) :
    Formula.ofTree formula.toTree = some formula := by
  induction formula with
  | equal first second =>
      simp [Formula.toTree, Formula.ofTree, tagged,
        Term.ofTree_toTree first, Term.ofTree_toTree second]
  | bottom => rfl
  | implies premise conclusion premiseBack conclusionBack =>
      simp [Formula.toTree, Formula.ofTree, tagged, premiseBack, conclusionBack]
  | universal body bodyBack =>
      simp [Formula.toTree, Formula.ofTree, tagged, bodyBack]

instance : Kafes.Sayi.Coded Formula where
  toTree := Formula.toTree
  ofTree := Formula.ofTree
  back := Formula.ofTree_toTree

def PRCode.code (function : PRCode) : Nat := Kafes.Sayi.code function
def PRCode.decode (number : Nat) : Option PRCode := Kafes.Sayi.decode PRCode number

theorem PRCode.decode_code (function : PRCode) :
    PRCode.decode function.code = some function := Kafes.Sayi.decode_code function

theorem PRCode.code_injective {first second : PRCode}
    (same : first.code = second.code) : first = second :=
  Kafes.Sayi.code_injective same

def PRArgs.code (arguments : PRArgs) : Nat := Kafes.Sayi.code arguments
def PRArgs.decode (number : Nat) : Option PRArgs := Kafes.Sayi.decode PRArgs number

theorem PRArgs.decode_code (arguments : PRArgs) :
    PRArgs.decode arguments.code = some arguments := Kafes.Sayi.decode_code arguments

theorem PRArgs.code_injective {first second : PRArgs}
    (same : first.code = second.code) : first = second :=
  Kafes.Sayi.code_injective same

def Term.code (term : Term) : Nat := Kafes.Sayi.code term
def Term.decode (number : Nat) : Option Term := Kafes.Sayi.decode Term number

theorem Term.decode_code (term : Term) :
    Term.decode term.code = some term := Kafes.Sayi.decode_code term

theorem Term.code_injective {first second : Term}
    (same : first.code = second.code) : first = second :=
  Kafes.Sayi.code_injective same

def TermArgs.code (arguments : TermArgs) : Nat := Kafes.Sayi.code arguments
def TermArgs.decode (number : Nat) : Option TermArgs := Kafes.Sayi.decode TermArgs number

theorem TermArgs.decode_code (arguments : TermArgs) :
    TermArgs.decode arguments.code = some arguments := Kafes.Sayi.decode_code arguments

theorem TermArgs.code_injective {first second : TermArgs}
    (same : first.code = second.code) : first = second :=
  Kafes.Sayi.code_injective same

def Formula.code (formula : Formula) : Nat := Kafes.Sayi.code formula
def Formula.decode (number : Nat) : Option Formula := Kafes.Sayi.decode Formula number

theorem Formula.decode_code (formula : Formula) :
    Formula.decode formula.code = some formula := Kafes.Sayi.decode_code formula

theorem Formula.code_injective {first second : Formula}
    (same : first.code = second.code) : first = second :=
  Kafes.Sayi.code_injective same

#print axioms PRCode.decode_code
#print axioms PRArgs.decode_code
#print axioms Term.decode_code
#print axioms TermArgs.decode_code
#print axioms Formula.decode_code
#print axioms Formula.code_injective

end Kafes.Aritmetik
