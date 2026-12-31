import Aritmetik.Kodlama
import Aritmetik.AgacIlkel

namespace Kafes.Aritmetik

open Kafes.Sayi (Tree)

mutual
theorem PRCode.toTree_of_ofTree (function : PRCode) (tree : Tree)
    (decoded : PRCode.ofTree tree = some function) : function.toTree = tree := by
  cases function with
  | zero arity =>
      unfold PRCode.ofTree at decoded
      split at decoded <;> (try split at decoded) <;> simp_all [PRCode.toTree]
      rfl
  | successor =>
      unfold PRCode.ofTree at decoded
      split at decoded <;> (try split at decoded) <;> simp_all [PRCode.toTree]
  | projection arity index =>
      unfold PRCode.ofTree at decoded
      split at decoded <;> (try split at decoded) <;> simp_all [PRCode.toTree]
      rfl
  | composition outer inners arity =>
      unfold PRCode.ofTree at decoded
      repeat' (first | split at decoded | simp_all)
      change (Tree.leaf 2).node (outer.toTree.node (inners.toTree.node (Tree.leaf arity))) = _
      simp only [Tree.node.injEq, true_and]
      constructor
      · apply PRCode.toTree_of_ofTree
        assumption
      · constructor
        · apply PRArgs.toTree_of_ofTree
          assumption
        · simp_all
  | recursion base step arity =>
      unfold PRCode.ofTree at decoded
      repeat' (first | split at decoded | simp_all)
      change (Tree.leaf 3).node (base.toTree.node (step.toTree.node (Tree.leaf arity))) = _
      simp only [Tree.node.injEq, true_and]
      constructor
      · apply PRCode.toTree_of_ofTree
        assumption
      · constructor
        · apply PRCode.toTree_of_ofTree
          assumption
        · simp_all

theorem PRArgs.toTree_of_ofTree (arguments : PRArgs) (tree : Tree)
    (decoded : PRArgs.ofTree tree = some arguments) : arguments.toTree = tree := by
  cases arguments with
  | nil =>
      unfold PRArgs.ofTree at decoded
      split at decoded <;> (try split at decoded) <;> simp_all [PRArgs.toTree]
  | cons head tail =>
      unfold PRArgs.ofTree at decoded
      repeat' (first | split at decoded | simp_all)
      change head.toTree.node tail.toTree = _
      simp only [Tree.node.injEq]
      constructor
      · apply PRCode.toTree_of_ofTree
        assumption
      · apply PRArgs.toTree_of_ofTree
        assumption
end

mutual
theorem Term.toTree_of_ofTree (term : Term) (tree : Tree)
    (decoded : Term.ofTree tree = some term) : term.toTree = tree := by
  cases term with
  | bound index =>
      unfold Term.ofTree at decoded
      repeat' (first | split at decoded | simp_all)
      simp_all [Term.toTree]
      rfl
  | zero =>
      unfold Term.ofTree at decoded
      repeat' (first | split at decoded | simp_all)
      rfl
  | successor inner =>
      unfold Term.ofTree at decoded
      repeat' (first | split at decoded | simp_all)
      change (Tree.leaf 1).node inner.toTree = _
      simp only [Tree.node.injEq, true_and]
      apply Term.toTree_of_ofTree
      assumption
  | add first second =>
      unfold Term.ofTree at decoded
      repeat' (first | split at decoded | simp_all)
      change (Tree.leaf 2).node (first.toTree.node second.toTree) = _
      simp only [Tree.node.injEq, true_and]
      constructor
      · apply Term.toTree_of_ofTree
        assumption
      · apply Term.toTree_of_ofTree
        assumption
  | multiply first second =>
      unfold Term.ofTree at decoded
      repeat' (first | split at decoded | simp_all)
      change (Tree.leaf 3).node (first.toTree.node second.toTree) = _
      simp only [Tree.node.injEq, true_and]
      constructor
      · apply Term.toTree_of_ofTree
        assumption
      · apply Term.toTree_of_ofTree
        assumption
  | call function arguments =>
      unfold Term.ofTree at decoded
      repeat' (first | split at decoded | simp_all)
      change (Tree.leaf 4).node (function.toTree.node arguments.toTree) = _
      simp only [Tree.node.injEq, true_and]
      constructor
      · apply PRCode.toTree_of_ofTree
        assumption
      · apply TermArgs.toTree_of_ofTree
        assumption

theorem TermArgs.toTree_of_ofTree (arguments : TermArgs) (tree : Tree)
    (decoded : TermArgs.ofTree tree = some arguments) : arguments.toTree = tree := by
  cases arguments with
  | nil =>
      unfold TermArgs.ofTree at decoded
      repeat' (first | split at decoded | simp_all)
      rfl
  | cons head tail =>
      unfold TermArgs.ofTree at decoded
      repeat' (first | split at decoded | simp_all)
      change head.toTree.node tail.toTree = _
      simp only [Tree.node.injEq]
      constructor
      · apply Term.toTree_of_ofTree
        assumption
      · apply TermArgs.toTree_of_ofTree
        assumption
end

theorem Formula.toTree_of_ofTree (formula : Formula) (tree : Tree)
    (decoded : Formula.ofTree tree = some formula) : formula.toTree = tree := by
  cases formula with
  | equal first second =>
      unfold Formula.ofTree at decoded
      repeat' (first | split at decoded | simp_all)
      change (Tree.leaf 0).node (first.toTree.node second.toTree) = _
      simp only [Tree.node.injEq, true_and]
      constructor
      · apply Term.toTree_of_ofTree
        assumption
      · apply Term.toTree_of_ofTree
        assumption
  | bottom =>
      unfold Formula.ofTree at decoded
      repeat' (first | split at decoded | simp_all)
      rfl
  | implies premise conclusion =>
      unfold Formula.ofTree at decoded
      repeat' (first | split at decoded | simp_all)
      change (Tree.leaf 1).node (premise.toTree.node conclusion.toTree) = _
      simp only [Tree.node.injEq, true_and]
      constructor
      · apply Formula.toTree_of_ofTree
        assumption
      · apply Formula.toTree_of_ofTree
        assumption
  | universal body =>
      unfold Formula.ofTree at decoded
      repeat' (first | split at decoded | simp_all)
      change (Tree.leaf 2).node body.toTree = _
      simp only [Tree.node.injEq, true_and]
      apply Formula.toTree_of_ofTree
      assumption

theorem Formula.code_of_decode (number : Nat) (formula : Formula)
    (decoded : Formula.decode number = some formula) : formula.code = number := by
  have parsed : Formula.ofTree (Kafes.Sayi.treeOf number) = some formula := decoded
  change (Formula.toTree formula).code = number
  rw [Formula.toTree_of_ofTree formula _ parsed]
  exact tree_code_of number

#print axioms PRCode.toTree_of_ofTree
#print axioms PRArgs.toTree_of_ofTree
#print axioms Term.toTree_of_ofTree
#print axioms TermArgs.toTree_of_ofTree
#print axioms Formula.toTree_of_ofTree
#print axioms Formula.code_of_decode

end Kafes.Aritmetik
