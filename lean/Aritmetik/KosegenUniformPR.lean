import Aritmetik.KosegenPR

namespace Kafes.Aritmetik

theorem prSyntaxArgsValid_iff (number : Nat) (table : List Nat)
    (codeFlags : ∀ index, index < number →
      (prSyntaxFlag 1 table index ↔ PRCode.decode index ≠ none))
    (argsFlags : ∀ index, index < number →
      (prSyntaxFlag 2 table index ↔ PRArgs.decode index ≠ none)) :
    prSyntaxArgsValid number table ↔ PRArgs.decode number ≠ none := by
  rw [prArgsDecode_node_iff]
  by_cases odd : number % 2 = 1
  · have half : number / 2 < number := by omega
    have left : leftChildCode number < number :=
      lt_of_le_of_lt (Kafes.Sayi.left_le _) half
    have right : rightChildCode number < number :=
      lt_of_le_of_lt (Kafes.Sayi.right_le _) half
    simp only [prSyntaxArgsValid, codeFlags _ left, argsFlags _ right]
  · simp [prSyntaxArgsValid, odd]

theorem prSyntaxFirst_composite (tag : Nat) (outer inners : Kafes.Sayi.Tree)
    (arity : Nat) :
    prSyntaxFirst ((Kafes.Sayi.Tree.node (.leaf tag)
      (.node outer (.node inners (.leaf arity)))).code) = outer.code := by
  change prSyntaxFirst (bitNodeCode (bitLeafCode tag)
    (bitNodeCode outer.code (bitNodeCode inners.code (bitLeafCode arity)))) =
      outer.code
  simp only [prSyntaxFirst, rightChildCode_node, leftChildCode_node]

theorem prSyntaxSecond_composite (tag : Nat) (outer inners : Kafes.Sayi.Tree)
    (arity : Nat) :
    prSyntaxSecond ((Kafes.Sayi.Tree.node (.leaf tag)
      (.node outer (.node inners (.leaf arity)))).code) = inners.code := by
  change prSyntaxSecond (bitNodeCode (bitLeafCode tag)
    (bitNodeCode outer.code (bitNodeCode inners.code (bitLeafCode arity)))) =
      inners.code
  simp only [prSyntaxSecond, prSyntaxRest, rightChildCode_node,
    leftChildCode_node]

theorem prSyntaxComposite_children_lt (tag : Nat)
    (outer inners : Kafes.Sayi.Tree) (arity : Nat) :
    outer.code < ((Kafes.Sayi.Tree.node (.leaf tag)
        (.node outer (.node inners (.leaf arity)))).code) ∧
      inners.code < ((Kafes.Sayi.Tree.node (.leaf tag)
        (.node outer (.node inners (.leaf arity)))).code) := by
  change outer.code < bitNodeCode (bitLeafCode tag)
      (bitNodeCode outer.code (bitNodeCode inners.code (bitLeafCode arity))) ∧
    inners.code < bitNodeCode (bitLeafCode tag)
      (bitNodeCode outer.code (bitNodeCode inners.code (bitLeafCode arity)))
  have outerLt := (bitNodeCode_children_lt outer.code
    (bitNodeCode inners.code (bitLeafCode arity))).1
  have innerLt := (bitNodeCode_children_lt inners.code (bitLeafCode arity)).1
  have pairLt := (bitNodeCode_children_lt outer.code
    (bitNodeCode inners.code (bitLeafCode arity))).2
  have nodeLt := (bitNodeCode_children_lt (bitLeafCode tag)
    (bitNodeCode outer.code (bitNodeCode inners.code (bitLeafCode arity)))).2
  exact ⟨outerLt.trans nodeLt, (innerLt.trans pairLt).trans nodeLt⟩

theorem prSyntaxCodeValid_tree_iff (tree : Kafes.Sayi.Tree)
    (table : List Nat)
    (codeFlags : ∀ index, index < tree.code →
      (prSyntaxFlag 1 table index ↔ PRCode.decode index ≠ none))
    (argsFlags : ∀ index, index < tree.code →
      (prSyntaxFlag 2 table index ↔ PRArgs.decode index ≠ none)) :
    prSyntaxCodeValid tree.code table ↔ PRCode.ofTree tree ≠ none := by
  simp only [prSyntaxCodeValid, prSyntaxZeroShape_iff,
    prSyntaxProjectionShape_iff, prSyntaxCompositeShape_iff,
    Kafes.Sayi.treeOf_code]
  have codeOfTree (subtree : Kafes.Sayi.Tree) :
      PRCode.decode subtree.code = PRCode.ofTree subtree := by
    change PRCode.ofTree (Kafes.Sayi.treeOf subtree.code) = _
    rw [Kafes.Sayi.treeOf_code]
  have argsOfTree (subtree : Kafes.Sayi.Tree) :
      PRArgs.decode subtree.code = PRArgs.ofTree subtree := by
    change PRArgs.ofTree (Kafes.Sayi.treeOf subtree.code) = _
    rw [Kafes.Sayi.treeOf_code]
  cases tree with
  | leaf value =>
      cases value <;> simp [Kafes.Sayi.Tree.code, PRCode.ofTree]
  | node first second =>
      cases first with
      | node left right => simp [PRCode.ofTree, Kafes.Sayi.Tree.code]
      | leaf tag =>
          cases tag with
          | zero => cases second <;> simp [PRCode.ofTree, Kafes.Sayi.Tree.code]
          | succ tag =>
              cases tag with
              | zero =>
                  cases second with
                  | leaf value => simp [PRCode.ofTree, Kafes.Sayi.Tree.code]
                  | node indexOne indexTwo =>
                      cases indexOne <;> cases indexTwo <;>
                        simp [PRCode.ofTree, Kafes.Sayi.Tree.code]
              | succ tag =>
                  cases tag with
                  | zero =>
                      cases second with
                      | leaf value => simp [PRCode.ofTree, Kafes.Sayi.Tree.code]
                      | node outer tail =>
                          cases tail with
                          | leaf arity =>
                              simp [PRCode.ofTree, prSyntaxFirst_composite,
                                prSyntaxSecond_composite, codeOfTree,
                                argsOfTree]
                              simp [Kafes.Sayi.Tree.code]
                          | node first second =>
                              cases second with
                              | leaf arity =>
                                  have children :=
                                    prSyntaxComposite_children_lt 2 outer first arity
                                  have outerFlag := codeFlags outer.code children.1
                                  have innerFlag := argsFlags first.code children.2
                                  simp [PRCode.ofTree, prSyntaxFirst_composite,
                                    prSyntaxSecond_composite, outerFlag,
                                    innerFlag, codeOfTree, argsOfTree]
                                  have nonzero :
                                      ((Kafes.Sayi.Tree.leaf 2).node
                                        (outer.node (first.node (.leaf arity)))).code ≠ 0 := by
                                    simp [Kafes.Sayi.Tree.code]
                                  simp only [nonzero, false_or]
                                  cases PRCode.ofTree outer <;>
                                    cases PRArgs.ofTree first <;> simp
                              | node left right =>
                                  simp [PRCode.ofTree, Kafes.Sayi.Tree.code]
                  | succ tag =>
                      cases tag with
                      | zero =>
                          cases second with
                          | leaf value => simp [PRCode.ofTree, Kafes.Sayi.Tree.code]
                          | node outer tail =>
                              cases tail with
                              | leaf arity =>
                                  simp [PRCode.ofTree, prSyntaxFirst_composite,
                                    prSyntaxSecond_composite, codeOfTree]
                                  simp [Kafes.Sayi.Tree.code]
                              | node first second =>
                                  cases second with
                                  | leaf arity =>
                                      have children :=
                                        prSyntaxComposite_children_lt 3 outer first arity
                                      have outerFlag := codeFlags outer.code children.1
                                      have innerFlag := codeFlags first.code children.2
                                      simp [PRCode.ofTree,
                                        prSyntaxFirst_composite,
                                        prSyntaxSecond_composite, outerFlag,
                                        innerFlag, codeOfTree]
                                      have nonzero :
                                          ((Kafes.Sayi.Tree.leaf 3).node
                                            (outer.node (first.node (.leaf arity)))).code ≠ 0 := by
                                        simp [Kafes.Sayi.Tree.code]
                                      simp only [nonzero, false_or]
                                      cases PRCode.ofTree outer <;>
                                        cases PRCode.ofTree first <;> simp
                                  | node left right =>
                                      simp [PRCode.ofTree, Kafes.Sayi.Tree.code]
                      | succ tag => simp [PRCode.ofTree, Kafes.Sayi.Tree.code]

theorem prSyntaxCodeValid_iff (number : Nat) (table : List Nat)
    (codeFlags : ∀ index, index < number →
      (prSyntaxFlag 1 table index ↔ PRCode.decode index ≠ none))
    (argsFlags : ∀ index, index < number →
      (prSyntaxFlag 2 table index ↔ PRArgs.decode index ≠ none)) :
    prSyntaxCodeValid number table ↔ PRCode.decode number ≠ none := by
  change prSyntaxCodeValid number table ↔
    PRCode.ofTree (Kafes.Sayi.treeOf number) ≠ none
  have codeFlagsTree : ∀ index, index < (Kafes.Sayi.treeOf number).code →
      (prSyntaxFlag 1 table index ↔ PRCode.decode index ≠ none) := by
    simpa only [tree_code_of] using codeFlags
  have argsFlagsTree : ∀ index, index < (Kafes.Sayi.treeOf number).code →
      (prSyntaxFlag 2 table index ↔ PRArgs.decode index ≠ none) := by
    simpa only [tree_code_of] using argsFlags
  simpa only [tree_code_of] using
    prSyntaxCodeValid_tree_iff (Kafes.Sayi.treeOf number) table
      codeFlagsTree argsFlagsTree

theorem prSyntaxStep_correct (number : Nat) (table : List Nat)
    (codeFlags : ∀ index, index < number →
      (prSyntaxFlag 1 table index ↔ PRCode.decode index ≠ none))
    (argsFlags : ∀ index, index < number →
      (prSyntaxFlag 2 table index ↔ PRArgs.decode index ≠ none)) :
    prSyntaxStep number table = prSyntaxTruth number := by
  simp only [prSyntaxStep, prSyntaxTruth,
    prSyntaxCodeValid_iff number table codeFlags argsFlags,
    prSyntaxArgsValid_iff number table codeFlags argsFlags]

theorem prSyntaxStep_sound (number : Nat) (table : List Nat)
    (previous : ∀ index, index < number →
      table[index]?.getD 0 = prSyntaxTruth index) :
    prSyntaxStep number table = prSyntaxTruth number := by
  apply prSyntaxStep_correct number table
  · intro index smaller
    exact (prSyntaxFlag_truth table index (previous index smaller)).1
  · intro index smaller
    exact (prSyntaxFlag_truth table index (previous index smaller)).2

theorem prSyntaxNumeric_correct (number : Nat) :
    prSyntaxNumeric number = prSyntaxTruth number := by
  exact uniformBitTable_sound
    (fun (_ : Nat) index table => prSyntaxStep index table)
    (fun (_ : Nat) index => prSyntaxTruth index) number (number + 1)
    (fun index table previous => prSyntaxStep_sound index table previous)
    number (by omega)

theorem prSyntaxNumeric_codeFlag (number : Nat) :
    prSyntaxNumeric number % 2 = 1 ↔ PRCode.decode number ≠ none := by
  rw [prSyntaxNumeric_correct, prSyntaxTruth]
  by_cases code : PRCode.decode number ≠ none <;>
    by_cases arguments : PRArgs.decode number ≠ none <;>
      simp [code, arguments]

def syntaxDepthCell (root number : Nat)
    (table : List (List Nat)) (depth : Nat) : Nat :=
  if depth + number > root then 0
  else if number = 0 then syntaxPack 1 1 1
  else if number % 2 = 0 then 0
  else
    let tag := leftChildCode number
    let body := rightChildCode number
    let first := leftChildCode body
    let second := rightChildCode body
    let firstTerm := syntaxTerm (syntaxReadRow table first depth)
    let secondTerm := syntaxTerm (syntaxReadRow table second depth)
    let firstFormula := syntaxFormula (syntaxReadRow table first depth)
    let secondFormula := syntaxFormula (syntaxReadRow table second depth)
    let term :=
      if tag = 0 ∧ body % 2 = 0 then
        boundDepthCode root depth (body / 2) + 1
      else if tag = 2 then
        syntaxUnaryValue 1 (syntaxTerm (syntaxReadRow table body depth))
      else if tag = 4 ∧ body % 2 = 1 then
        syntaxUnaryValue 2 (syntaxBinaryValue firstTerm secondTerm)
      else if tag = 6 ∧ body % 2 = 1 then
        syntaxUnaryValue 3 (syntaxBinaryValue firstTerm secondTerm)
      else if tag = 8 ∧ body % 2 = 1 ∧
          prSyntaxNumeric first % 2 = 1 then
        syntaxUnaryValue 4 (syntaxBinaryValue (first + 1)
          (syntaxArguments (syntaxReadRow table second depth)))
      else 0
    let arguments := syntaxBinaryValue
      (syntaxTerm (syntaxReadRow table tag depth))
      (syntaxArguments (syntaxReadRow table body depth))
    let formula :=
      if tag = 0 ∧ body % 2 = 1 then
        syntaxUnaryValue 0 (syntaxBinaryValue firstTerm secondTerm)
      else if tag = 2 ∧ body % 2 = 1 then
        syntaxUnaryValue 1 (syntaxBinaryValue firstFormula secondFormula)
      else if tag = 4 then
        syntaxUnaryValue 2
          (syntaxFormula (syntaxReadRow table body (depth + 1)))
      else 0
    syntaxPack term arguments formula

abbrev SyntaxDepthInput := (Nat × Nat) × (List (List Nat) × Nat)

theorem syntaxDepthCell_primrec :
    Primrec (fun state : SyntaxDepthInput =>
      syntaxDepthCell state.1.1 state.1.2 state.2.1 state.2.2) := by
  have root : Primrec (fun state : SyntaxDepthInput => state.1.1) :=
    Primrec.fst.comp Primrec.fst
  have number : Primrec (fun state : SyntaxDepthInput => state.1.2) :=
    Primrec.snd.comp Primrec.fst
  have table : Primrec (fun state : SyntaxDepthInput => state.2.1) :=
    Primrec.fst.comp Primrec.snd
  have depth : Primrec (fun state : SyntaxDepthInput => state.2.2) :=
    Primrec.snd.comp Primrec.snd
  have tag : Primrec (fun state : SyntaxDepthInput =>
      leftChildCode state.1.2) := leftChildCode_primrec.comp number
  have body : Primrec (fun state : SyntaxDepthInput =>
      rightChildCode state.1.2) := rightChildCode_primrec.comp number
  have first : Primrec (fun state : SyntaxDepthInput =>
      leftChildCode (rightChildCode state.1.2)) :=
    leftChildCode_primrec.comp body
  have second : Primrec (fun state : SyntaxDepthInput =>
      rightChildCode (rightChildCode state.1.2)) :=
    rightChildCode_primrec.comp body
  have read (index depthIndex : SyntaxDepthInput → Nat)
      (indexPrimitive : Primrec index)
      (depthPrimitive : Primrec depthIndex) :
      Primrec (fun state : SyntaxDepthInput =>
        syntaxReadRow state.2.1 (index state) (depthIndex state)) :=
    (syntaxReadRow_primrec.comp
      (Primrec.pair table (Primrec.pair indexPrimitive depthPrimitive))).of_eq
        (fun _ => rfl)
  have readTerm (index depthIndex : SyntaxDepthInput → Nat)
      (indexPrimitive : Primrec index)
      (depthPrimitive : Primrec depthIndex) :
      Primrec (fun state : SyntaxDepthInput =>
        syntaxTerm (syntaxReadRow state.2.1 (index state) (depthIndex state))) :=
    syntaxTerm_primrec.comp (read index depthIndex indexPrimitive depthPrimitive)
  have readArgs (index depthIndex : SyntaxDepthInput → Nat)
      (indexPrimitive : Primrec index)
      (depthPrimitive : Primrec depthIndex) :
      Primrec (fun state : SyntaxDepthInput =>
        syntaxArguments (syntaxReadRow state.2.1 (index state)
          (depthIndex state))) :=
    syntaxArguments_primrec.comp
      (read index depthIndex indexPrimitive depthPrimitive)
  have readFormula (index depthIndex : SyntaxDepthInput → Nat)
      (indexPrimitive : Primrec index)
      (depthPrimitive : Primrec depthIndex) :
      Primrec (fun state : SyntaxDepthInput =>
        syntaxFormula (syntaxReadRow state.2.1 (index state)
          (depthIndex state))) :=
    syntaxFormula_primrec.comp
      (read index depthIndex indexPrimitive depthPrimitive)
  have firstTerm := readTerm _ _ first depth
  have secondTerm := readTerm _ _ second depth
  have firstFormula := readFormula _ _ first depth
  have secondFormula := readFormula _ _ second depth
  have pairedTerm : Primrec (fun state : SyntaxDepthInput =>
      syntaxBinaryValue
        (syntaxTerm (syntaxReadRow state.2.1
          (leftChildCode (rightChildCode state.1.2)) state.2.2))
        (syntaxTerm (syntaxReadRow state.2.1
          (rightChildCode (rightChildCode state.1.2)) state.2.2))) :=
    syntaxBinaryValue_primrec.comp firstTerm secondTerm
  have pairedFormula : Primrec (fun state : SyntaxDepthInput =>
      syntaxBinaryValue
        (syntaxFormula (syntaxReadRow state.2.1
          (leftChildCode (rightChildCode state.1.2)) state.2.2))
        (syntaxFormula (syntaxReadRow state.2.1
          (rightChildCode (rightChildCode state.1.2)) state.2.2))) :=
    syntaxBinaryValue_primrec.comp firstFormula secondFormula
  have divideBody : Primrec (fun state : SyntaxDepthInput =>
      rightChildCode state.1.2 / 2) :=
    Primrec.nat_div.comp body (Primrec.const 2)
  have bound : Primrec (fun state : SyntaxDepthInput =>
      boundDepthCode state.1.1 state.2.2
        (rightChildCode state.1.2 / 2) + 1) :=
    (Primrec.succ.comp (boundDepthPaired_primrec.comp
      (sayi_pair_primrec.comp root depth) divideBody)).of_eq (fun _ => by
        simp only [boundDepthPaired, (Kafes.Sayi.unpair _ _).1,
          (Kafes.Sayi.unpair _ _).2])
  have successorValue := syntaxUnaryValue_primrec.comp
    (Primrec.const 1) (readTerm _ _ body depth)
  have additionValue := syntaxUnaryValue_primrec.comp
    (Primrec.const 2) pairedTerm
  have multiplicationValue := syntaxUnaryValue_primrec.comp
    (Primrec.const 3) pairedTerm
  have functionValue : Primrec (fun state : SyntaxDepthInput =>
      syntaxUnaryValue 4 (syntaxBinaryValue
        (leftChildCode (rightChildCode state.1.2) + 1)
        (syntaxArguments (syntaxReadRow state.2.1
          (rightChildCode (rightChildCode state.1.2)) state.2.2)))) :=
    syntaxUnaryValue_primrec.comp (Primrec.const 4)
      (syntaxBinaryValue_primrec.comp (Primrec.succ.comp first)
        (readArgs _ _ second depth))
  have argumentValue := syntaxBinaryValue_primrec.comp
    (readTerm _ _ tag depth) (readArgs _ _ body depth)
  have equalityValue := syntaxUnaryValue_primrec.comp
    (Primrec.const 0) pairedTerm
  have implicationValue := syntaxUnaryValue_primrec.comp
    (Primrec.const 1) pairedFormula
  have universalValue := syntaxUnaryValue_primrec.comp
    (Primrec.const 2) (readFormula _ _ body (Primrec.succ.comp depth))
  have isTag (value : Nat) :
      PrimrecPred (fun state : SyntaxDepthInput =>
        leftChildCode state.1.2 = value) :=
    Primrec.eq.comp tag (Primrec.const value)
  have evenBody : PrimrecPred (fun state : SyntaxDepthInput =>
      rightChildCode state.1.2 % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp body (Primrec.const 2))
      (Primrec.const 0)
  have oddBody : PrimrecPred (fun state : SyntaxDepthInput =>
      rightChildCode state.1.2 % 2 = 1) :=
    Primrec.eq.comp (Primrec.nat_mod.comp body (Primrec.const 2))
      (Primrec.const 1)
  have functionValid : PrimrecPred (fun state : SyntaxDepthInput =>
      prSyntaxNumeric (leftChildCode (rightChildCode state.1.2)) % 2 = 1) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp (prSyntaxNumeric_primrec.comp first)
        (Primrec.const 2)) (Primrec.const 1)
  have termValue : Primrec (fun state : SyntaxDepthInput =>
      if leftChildCode state.1.2 = 0 ∧
          rightChildCode state.1.2 % 2 = 0 then
        boundDepthCode state.1.1 state.2.2
          (rightChildCode state.1.2 / 2) + 1
      else if leftChildCode state.1.2 = 2 then
        syntaxUnaryValue 1 (syntaxTerm
          (syntaxReadRow state.2.1 (rightChildCode state.1.2) state.2.2))
      else if leftChildCode state.1.2 = 4 ∧
          rightChildCode state.1.2 % 2 = 1 then
        syntaxUnaryValue 2 (syntaxBinaryValue
          (syntaxTerm (syntaxReadRow state.2.1
            (leftChildCode (rightChildCode state.1.2)) state.2.2))
          (syntaxTerm (syntaxReadRow state.2.1
            (rightChildCode (rightChildCode state.1.2)) state.2.2)))
      else if leftChildCode state.1.2 = 6 ∧
          rightChildCode state.1.2 % 2 = 1 then
        syntaxUnaryValue 3 (syntaxBinaryValue
          (syntaxTerm (syntaxReadRow state.2.1
            (leftChildCode (rightChildCode state.1.2)) state.2.2))
          (syntaxTerm (syntaxReadRow state.2.1
            (rightChildCode (rightChildCode state.1.2)) state.2.2)))
      else if leftChildCode state.1.2 = 8 ∧
          rightChildCode state.1.2 % 2 = 1 ∧
          prSyntaxNumeric (leftChildCode (rightChildCode state.1.2)) % 2 = 1 then
        syntaxUnaryValue 4 (syntaxBinaryValue
          (leftChildCode (rightChildCode state.1.2) + 1)
          (syntaxArguments (syntaxReadRow state.2.1
            (rightChildCode (rightChildCode state.1.2)) state.2.2)))
      else 0) :=
    (Primrec.ite ((isTag 0).and evenBody) bound
      (Primrec.ite (isTag 2) successorValue
        (Primrec.ite ((isTag 4).and oddBody) additionValue
          (Primrec.ite ((isTag 6).and oddBody) multiplicationValue
            (Primrec.ite ((isTag 8).and (oddBody.and functionValid))
              functionValue (Primrec.const 0)))))).of_eq (fun _ => rfl)
  have formulaValue : Primrec (fun state : SyntaxDepthInput =>
      if leftChildCode state.1.2 = 0 ∧
          rightChildCode state.1.2 % 2 = 1 then
        syntaxUnaryValue 0 (syntaxBinaryValue
          (syntaxTerm (syntaxReadRow state.2.1
            (leftChildCode (rightChildCode state.1.2)) state.2.2))
          (syntaxTerm (syntaxReadRow state.2.1
            (rightChildCode (rightChildCode state.1.2)) state.2.2)))
      else if leftChildCode state.1.2 = 2 ∧
          rightChildCode state.1.2 % 2 = 1 then
        syntaxUnaryValue 1 (syntaxBinaryValue
          (syntaxFormula (syntaxReadRow state.2.1
            (leftChildCode (rightChildCode state.1.2)) state.2.2))
          (syntaxFormula (syntaxReadRow state.2.1
            (rightChildCode (rightChildCode state.1.2)) state.2.2)))
      else if leftChildCode state.1.2 = 4 then
        syntaxUnaryValue 2 (syntaxFormula
          (syntaxReadRow state.2.1 (rightChildCode state.1.2)
            (state.2.2 + 1)))
      else 0) :=
    (Primrec.ite ((isTag 0).and oddBody) equalityValue
      (Primrec.ite ((isTag 2).and oddBody) implicationValue
        (Primrec.ite (isTag 4) universalValue (Primrec.const 0)))).of_eq
          (fun _ => rfl)
  have core : Primrec (fun state : SyntaxDepthInput =>
      syntaxPack
        (if leftChildCode state.1.2 = 0 ∧
            rightChildCode state.1.2 % 2 = 0 then
          boundDepthCode state.1.1 state.2.2
            (rightChildCode state.1.2 / 2) + 1
        else if leftChildCode state.1.2 = 2 then
          syntaxUnaryValue 1 (syntaxTerm
            (syntaxReadRow state.2.1 (rightChildCode state.1.2) state.2.2))
        else if leftChildCode state.1.2 = 4 ∧
            rightChildCode state.1.2 % 2 = 1 then
          syntaxUnaryValue 2 (syntaxBinaryValue
            (syntaxTerm (syntaxReadRow state.2.1
              (leftChildCode (rightChildCode state.1.2)) state.2.2))
            (syntaxTerm (syntaxReadRow state.2.1
              (rightChildCode (rightChildCode state.1.2)) state.2.2)))
        else if leftChildCode state.1.2 = 6 ∧
            rightChildCode state.1.2 % 2 = 1 then
          syntaxUnaryValue 3 (syntaxBinaryValue
            (syntaxTerm (syntaxReadRow state.2.1
              (leftChildCode (rightChildCode state.1.2)) state.2.2))
            (syntaxTerm (syntaxReadRow state.2.1
              (rightChildCode (rightChildCode state.1.2)) state.2.2)))
        else if leftChildCode state.1.2 = 8 ∧
            rightChildCode state.1.2 % 2 = 1 ∧
            prSyntaxNumeric (leftChildCode (rightChildCode state.1.2)) % 2 = 1 then
          syntaxUnaryValue 4 (syntaxBinaryValue
            (leftChildCode (rightChildCode state.1.2) + 1)
            (syntaxArguments (syntaxReadRow state.2.1
              (rightChildCode (rightChildCode state.1.2)) state.2.2)))
        else 0)
        (syntaxBinaryValue
          (syntaxTerm (syntaxReadRow state.2.1
            (leftChildCode state.1.2) state.2.2))
          (syntaxArguments (syntaxReadRow state.2.1
            (rightChildCode state.1.2) state.2.2)))
        (if leftChildCode state.1.2 = 0 ∧
            rightChildCode state.1.2 % 2 = 1 then
          syntaxUnaryValue 0 (syntaxBinaryValue
            (syntaxTerm (syntaxReadRow state.2.1
              (leftChildCode (rightChildCode state.1.2)) state.2.2))
            (syntaxTerm (syntaxReadRow state.2.1
              (rightChildCode (rightChildCode state.1.2)) state.2.2)))
        else if leftChildCode state.1.2 = 2 ∧
            rightChildCode state.1.2 % 2 = 1 then
          syntaxUnaryValue 1 (syntaxBinaryValue
            (syntaxFormula (syntaxReadRow state.2.1
              (leftChildCode (rightChildCode state.1.2)) state.2.2))
            (syntaxFormula (syntaxReadRow state.2.1
              (rightChildCode (rightChildCode state.1.2)) state.2.2)))
        else if leftChildCode state.1.2 = 4 then
          syntaxUnaryValue 2 (syntaxFormula
            (syntaxReadRow state.2.1 (rightChildCode state.1.2)
              (state.2.2 + 1)))
        else 0)) :=
    (syntaxPack_primrec.comp
      (Primrec.pair termValue (Primrec.pair argumentValue formulaValue))).of_eq
        (fun _ => rfl)
  have outside : PrimrecPred (fun state : SyntaxDepthInput =>
      state.2.2 + state.1.2 > state.1.1) :=
    Primrec.nat_lt.comp root (Primrec.nat_add.comp depth number)
  have zero : PrimrecPred (fun state : SyntaxDepthInput =>
      state.1.2 = 0) := Primrec.eq.comp number (Primrec.const 0)
  have even : PrimrecPred (fun state : SyntaxDepthInput =>
      state.1.2 % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp number (Primrec.const 2))
      (Primrec.const 0)
  exact (Primrec.ite outside (Primrec.const 0)
    (Primrec.ite zero (Primrec.const (syntaxPack 1 1 1))
      (Primrec.ite even (Primrec.const 0) core))).of_eq (fun _ => rfl)

def syntaxDepthRow (root number : Nat)
    (table : List (List Nat)) : List Nat :=
  (List.range (root + 1)).map (syntaxDepthCell root number table)

theorem syntaxDepthRow_length (root number : Nat)
    (table : List (List Nat)) :
    (syntaxDepthRow root number table).length = root + 1 := by
  simp [syntaxDepthRow]

theorem syntaxDepthRow_primrec :
    Primrec₂ (fun root : Nat => fun indexed : Nat × List (List Nat) =>
      syntaxDepthRow root indexed.1 indexed.2) := by
  have element : Primrec₂
      (fun source : Nat × (Nat × List (List Nat)) =>
        fun depth : Nat =>
          syntaxDepthCell source.1 source.2.1 source.2.2 depth) := by
    have state : Primrec
        (fun input : (Nat × (Nat × List (List Nat))) × Nat =>
          (((input.1.1, input.1.2.1), (input.1.2.2, input.2)) :
            SyntaxDepthInput)) :=
      Primrec.pair
        (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          Primrec.snd)
    exact (syntaxDepthCell_primrec.comp state).to₂.of_eq (fun _ _ => rfl)
  have row : Primrec (fun source : Nat × (Nat × List (List Nat)) =>
      syntaxDepthRow source.1 source.2.1 source.2.2) :=
    (Primrec.list_map
      (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
      element).of_eq (fun _ => rfl)
  exact row.to₂

def syntaxDepthTable (root : Nat) : List (List Nat) :=
  uniformSyntaxTable (fun input index table => syntaxDepthRow input index table)
    root (root + 1)

theorem syntaxDepthTable_primrec : Primrec syntaxDepthTable :=
  ((uniformSyntaxTable_primrec
    (fun input index table => syntaxDepthRow input index table)
    syntaxDepthRow_primrec).comp Primrec.id
      (Primrec.succ.comp Primrec.id)).of_eq (fun _ => rfl)

def syntaxDepthOutput (root : Nat) : Nat :=
  syntaxFormula (syntaxReadRow (syntaxDepthTable root) root 0) - 1

def syntaxDecodedCell (root number depth : Nat) : Nat :=
  if depth + number > root then 0
  else syntaxPack
    ((Term.decode number |>.map
      (fun term => (term.instantiateDepth depth root).code + 1)).getD 0)
    ((TermArgs.decode number |>.map
      (fun arguments => (arguments.instantiateDepth depth root).code + 1)).getD 0)
    ((Formula.decode number |>.map
      (fun formula => (formula.instantiateDepth depth root).code + 1)).getD 0)

def syntaxDecodedRow (root number : Nat) : List Nat :=
  (List.range (root + 1)).map (syntaxDecodedCell root number)

theorem syntaxDecodedCell_fields (root number depth : Nat)
    (inside : depth + number ≤ root) :
    syntaxTerm (syntaxDecodedCell root number depth) =
        ((Term.decode number |>.map
          (fun term => (term.instantiateDepth depth root).code + 1)).getD 0) ∧
      syntaxArguments (syntaxDecodedCell root number depth) =
        ((TermArgs.decode number |>.map
          (fun arguments =>
            (arguments.instantiateDepth depth root).code + 1)).getD 0) ∧
      syntaxFormula (syntaxDecodedCell root number depth) =
        ((Formula.decode number |>.map
          (fun formula =>
            (formula.instantiateDepth depth root).code + 1)).getD 0) := by
  have notOutside : ¬ depth + number > root := by omega
  simp only [syntaxDecodedCell, notOutside, ↓reduceIte,
    syntaxPack_term, syntaxPack_arguments, syntaxPack_formula]
  simp

theorem syntaxReadRow_decoded (root number depth : Nat)
    (table : List (List Nat))
    (row : table[number]? = some (syntaxDecodedRow root number))
    (depthBound : depth ≤ root) :
    syntaxReadRow table number depth =
      syntaxDecodedCell root number depth := by
  simp only [syntaxReadRow, row, Option.getD_some, syntaxDecodedRow,
    List.getElem?_map, List.getElem?_range,
    Nat.lt_succ_of_le depthBound, Option.map_some]

theorem syntaxUnaryValue_decoded (tag : Nat) (decoded : Option Nat) :
    syntaxUnaryValue tag ((decoded.map (· + 1)).getD 0) =
      (decoded.map (fun code => bitNodeCode (bitLeafCode tag) code + 1)).getD 0 := by
  cases decoded with
  | none => rfl
  | some code => simp [syntaxUnaryValue]

theorem syntaxBinaryValue_decoded (first second : Option Nat) :
    syntaxBinaryValue ((first.map (· + 1)).getD 0)
        ((second.map (· + 1)).getD 0) =
      ((first.bind fun firstCode => second.map fun secondCode =>
        bitNodeCode firstCode secondCode + 1).getD 0) := by
  cases first <;> cases second <;> simp [syntaxBinaryValue]

theorem syntaxDepthCell_leaf (root depth value : Nat)
    (table : List (List Nat)) :
    syntaxDepthCell root (bitLeafCode value) table depth =
      syntaxDecodedCell root (bitLeafCode value) depth := by
  by_cases outside : root < depth + bitLeafCode value
  · simp [syntaxDepthCell, syntaxDecodedCell, outside]
  · have inside : ¬ depth + bitLeafCode value > root := by omega
    cases value with
    | zero =>
        have treeZero : Kafes.Sayi.treeOf 0 = .leaf 0 := by
          simpa only [Kafes.Sayi.Tree.code] using
            (Kafes.Sayi.treeOf_code (.leaf 0))
        have termZero : Term.decode 0 = some .zero := by
          change Term.ofTree (Kafes.Sayi.treeOf 0) = _
          rw [treeZero]
          rfl
        have argumentsZero : TermArgs.decode 0 = some .nil := by
          change TermArgs.ofTree (Kafes.Sayi.treeOf 0) = _
          rw [treeZero]
          rfl
        have formulaZero : Formula.decode 0 = some .bottom := by
          change Formula.ofTree (Kafes.Sayi.treeOf 0) = _
          rw [treeZero]
          rfl
        have termCodeZero : (Term.zero).code = 0 := by
          change (Term.zero.toTree).code = 0
          rfl
        have argumentsCodeZero : (TermArgs.nil).code = 0 := by
          change (TermArgs.nil.toTree).code = 0
          rfl
        have formulaCodeZero : (Formula.bottom).code = 0 := by
          change (Formula.bottom.toTree).code = 0
          rfl
        simp only [bitLeafCode] at outside inside
        simp [syntaxDepthCell, syntaxDecodedCell, bitLeafCode,
          termZero, argumentsZero, formulaZero,
          Term.instantiateDepth, TermArgs.instantiateDepth, Formula.instantiateDepth,
          termCodeZero, argumentsCodeZero, formulaCodeZero]
    | succ value =>
        have tree : Kafes.Sayi.treeOf (bitLeafCode (value + 1)) =
            .leaf (value + 1) := by
          simpa only [bitLeafCode, Kafes.Sayi.Tree.code] using
            (Kafes.Sayi.treeOf_code (.leaf (value + 1)))
        have termNone : Term.decode (bitLeafCode (value + 1)) = none := by
          change Term.ofTree (Kafes.Sayi.treeOf _) = none
          rw [tree]
          rfl
        have argumentsNone : TermArgs.decode (bitLeafCode (value + 1)) = none := by
          change TermArgs.ofTree (Kafes.Sayi.treeOf _) = none
          rw [tree]
          rfl
        have formulaNone : Formula.decode (bitLeafCode (value + 1)) = none := by
          change Formula.ofTree (Kafes.Sayi.treeOf _) = none
          rw [tree]
          rfl
        simp only [bitLeafCode] at termNone argumentsNone formulaNone outside inside
        simp [syntaxDepthCell, syntaxDecodedCell, bitLeafCode,
          termNone, argumentsNone, formulaNone, syntaxPack, Kafes.Sayi.pair,
          outside]

theorem syntaxDepthRow_leaf (root value : Nat)
    (table : List (List Nat)) :
    syntaxDepthRow root (bitLeafCode value) table =
      syntaxDecodedRow root (bitLeafCode value) := by
  simp only [syntaxDepthRow, syntaxDecodedRow]
  exact List.map_congr_left (fun depth present => syntaxDepthCell_leaf root depth value table)

theorem syntaxDepthCell_node_arguments (root depth : Nat)
    (first second : Kafes.Sayi.Tree) (table : List (List Nat))
    (inside : depth + (Kafes.Sayi.Tree.node first second).code ≤ root)
    (firstRead : syntaxReadRow table first.code depth =
      syntaxDecodedCell root first.code depth)
    (secondRead : syntaxReadRow table second.code depth =
      syntaxDecodedCell root second.code depth) :
    syntaxArguments (syntaxDepthCell root
        (Kafes.Sayi.Tree.node first second).code table depth) =
      ((TermArgs.decode (Kafes.Sayi.Tree.node first second).code |>.map
        (fun arguments =>
          (arguments.instantiateDepth depth root).code + 1)).getD 0) := by
  have firstInside : depth + first.code ≤ root := by
    have smaller := (bitNodeCode_children_lt first.code second.code).1
    change depth + bitNodeCode first.code second.code ≤ root at inside
    omega
  have secondInside : depth + second.code ≤ root := by
    have smaller := (bitNodeCode_children_lt first.code second.code).2
    change depth + bitNodeCode first.code second.code ≤ root at inside
    omega
  have firstField : syntaxTerm (syntaxReadRow table first.code depth) =
      ((Term.decode first.code |>.map
        (fun term => (term.instantiateDepth depth root).code + 1)).getD 0) := by
    rw [firstRead]
    exact (syntaxDecodedCell_fields root first.code depth firstInside).1
  have secondField : syntaxArguments (syntaxReadRow table second.code depth) =
      ((TermArgs.decode second.code |>.map
        (fun arguments => (arguments.instantiateDepth depth root).code + 1)).getD 0) := by
    rw [secondRead]
    exact (syntaxDecodedCell_fields root second.code depth secondInside).2.1
  have decodeFirst : Term.decode first.code = Term.ofTree first := by
    change Term.ofTree (Kafes.Sayi.treeOf first.code) = _
    rw [Kafes.Sayi.treeOf_code]
  have decodeSecond : TermArgs.decode second.code = TermArgs.ofTree second := by
    change TermArgs.ofTree (Kafes.Sayi.treeOf second.code) = _
    rw [Kafes.Sayi.treeOf_code]
  have decodeNode : TermArgs.decode (Kafes.Sayi.Tree.node first second).code =
      TermArgs.ofTree (.node first second) := by
    change TermArgs.ofTree (Kafes.Sayi.treeOf (Kafes.Sayi.Tree.node first second).code) = _
    rw [Kafes.Sayi.treeOf_code]
  have notOutside : ¬ depth + bitNodeCode first.code second.code > root := by
    change depth + bitNodeCode first.code second.code ≤ root at inside
    omega
  have nodeNonzero : bitNodeCode first.code second.code ≠ 0 := by
    unfold bitNodeCode
    omega
  have nodeOdd : bitNodeCode first.code second.code % 2 = 1 := by
    unfold bitNodeCode
    omega
  have decodeNode' : TermArgs.decode (bitNodeCode first.code second.code) =
      TermArgs.ofTree (.node first second) := by
    simpa only [Kafes.Sayi.Tree.code, bitNodeCode] using decodeNode
  change syntaxArguments (syntaxDepthCell root
      (bitNodeCode first.code second.code) table depth) =
    ((TermArgs.decode (bitNodeCode first.code second.code) |>.map
      (fun arguments => (arguments.instantiateDepth depth root).code + 1)).getD 0)
  simp only [syntaxDepthCell, notOutside, nodeNonzero, nodeOdd,
    leftChildCode_node, rightChildCode_node, ↓reduceIte]
  simp only [one_ne_zero, ↓reduceIte]
  rw [syntaxPack_arguments]
  simp only [firstField, secondField,
    decodeNode', decodeFirst, decodeSecond]
  cases term : Term.ofTree first <;> cases arguments : TermArgs.ofTree second <;>
    simp [TermArgs.ofTree, term, arguments, syntaxBinaryValue,
      TermArgs.instantiateDepth]
  rfl

theorem syntaxDepthCell_universal_formula (root depth : Nat)
    (body : Kafes.Sayi.Tree) (table : List (List Nat))
    (inside : depth + (Kafes.Sayi.Tree.node (.leaf 2) body).code ≤ root)
    (bodyRead : syntaxReadRow table body.code (depth + 1) =
      syntaxDecodedCell root body.code (depth + 1)) :
    syntaxFormula (syntaxDepthCell root
        (Kafes.Sayi.Tree.node (.leaf 2) body).code table depth) =
      ((Formula.decode (Kafes.Sayi.Tree.node (.leaf 2) body).code |>.map
        (fun formula => (formula.instantiateDepth depth root).code + 1)).getD 0) := by
  have bodyInside : depth + 1 + body.code ≤ root := by
    have smaller := (bitNodeCode_children_lt 4 body.code).2
    change depth + bitNodeCode 4 body.code ≤ root at inside
    omega
  have bodyField : syntaxFormula (syntaxReadRow table body.code (depth + 1)) =
      ((Formula.decode body.code |>.map
        (fun formula => (formula.instantiateDepth (depth + 1) root).code + 1)).getD 0) := by
    rw [bodyRead]
    exact (syntaxDecodedCell_fields root body.code (depth + 1) bodyInside).2.2
  have decodeBody : Formula.decode body.code = Formula.ofTree body := by
    change Formula.ofTree (Kafes.Sayi.treeOf body.code) = _
    rw [Kafes.Sayi.treeOf_code]
  have decodeNode : Formula.decode (bitNodeCode 4 body.code) =
      (Formula.ofTree body).map Formula.universal := by
    change Formula.ofTree (Kafes.Sayi.treeOf
      (Kafes.Sayi.Tree.node (.leaf 2) body).code) = _
    rw [Kafes.Sayi.treeOf_code]
    rfl
  have notOutside : ¬ depth + bitNodeCode 4 body.code > root := by
    change depth + bitNodeCode 4 body.code ≤ root at inside
    omega
  have nodeNonzero : bitNodeCode 4 body.code ≠ 0 := by
    unfold bitNodeCode
    omega
  have nodeOdd : bitNodeCode 4 body.code % 2 = 1 := by
    unfold bitNodeCode
    omega
  change syntaxFormula (syntaxDepthCell root (bitNodeCode 4 body.code) table depth) =
    ((Formula.decode (bitNodeCode 4 body.code) |>.map
      (fun formula => (formula.instantiateDepth depth root).code + 1)).getD 0)
  simp only [syntaxDepthCell, notOutside, nodeNonzero, nodeOdd,
    leftChildCode_node, rightChildCode_node, ↓reduceIte]
  simp only [one_ne_zero, ↓reduceIte]
  rw [syntaxPack_formula]
  simp only [show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 2 by decide,
    false_and, ↓reduceIte, if_true, bodyField, decodeNode, decodeBody]
  cases decoded : Formula.ofTree body with
  | none => simp [syntaxUnaryValue]
  | some formula =>
      simp [Formula.instantiateDepth, syntaxUnaryValue]
      rfl

theorem syntaxDepthCell_equal_formula (root depth : Nat)
    (first second : Kafes.Sayi.Tree) (table : List (List Nat))
    (inside : depth +
      (Kafes.Sayi.Tree.node (.leaf 0) (.node first second)).code ≤ root)
    (firstRead : syntaxReadRow table first.code depth =
      syntaxDecodedCell root first.code depth)
    (secondRead : syntaxReadRow table second.code depth =
      syntaxDecodedCell root second.code depth) :
    syntaxFormula (syntaxDepthCell root
        (Kafes.Sayi.Tree.node (.leaf 0) (.node first second)).code
        table depth) =
      ((Formula.decode
        (Kafes.Sayi.Tree.node (.leaf 0) (.node first second)).code |>.map
          (fun formula => (formula.instantiateDepth depth root).code + 1)).getD 0) := by
  have children := bitNodeCode_children_lt first.code second.code
  have bodySmaller :=
    (bitNodeCode_children_lt 0 (bitNodeCode first.code second.code)).2
  have firstInside : depth + first.code ≤ root := by
    change depth + bitNodeCode 0 (bitNodeCode first.code second.code) ≤ root at inside
    omega
  have secondInside : depth + second.code ≤ root := by
    change depth + bitNodeCode 0 (bitNodeCode first.code second.code) ≤ root at inside
    omega
  have firstField : syntaxTerm (syntaxReadRow table first.code depth) =
      ((Term.decode first.code |>.map
        (fun term => (term.instantiateDepth depth root).code + 1)).getD 0) := by
    rw [firstRead]
    exact (syntaxDecodedCell_fields root first.code depth firstInside).1
  have secondField : syntaxTerm (syntaxReadRow table second.code depth) =
      ((Term.decode second.code |>.map
        (fun term => (term.instantiateDepth depth root).code + 1)).getD 0) := by
    rw [secondRead]
    exact (syntaxDecodedCell_fields root second.code depth secondInside).1
  have decodeFirst : Term.decode first.code = Term.ofTree first := by
    change Term.ofTree (Kafes.Sayi.treeOf first.code) = _
    rw [Kafes.Sayi.treeOf_code]
  have decodeSecond : Term.decode second.code = Term.ofTree second := by
    change Term.ofTree (Kafes.Sayi.treeOf second.code) = _
    rw [Kafes.Sayi.treeOf_code]
  have decodeNode : Formula.decode
      (bitNodeCode 0 (bitNodeCode first.code second.code)) =
      (do let firstTerm ← Term.ofTree first
          let secondTerm ← Term.ofTree second
          return Formula.equal firstTerm secondTerm) := by
    change Formula.ofTree (Kafes.Sayi.treeOf
      (Kafes.Sayi.Tree.node (.leaf 0) (.node first second)).code) = _
    rw [Kafes.Sayi.treeOf_code]
    simp only [Formula.ofTree]
    cases firstTerm : Term.ofTree first <;>
      cases secondTerm : Term.ofTree second <;>
        simp [firstTerm, secondTerm]
  have notOutside :
      ¬ depth + bitNodeCode 0 (bitNodeCode first.code second.code) > root := by
    change depth + bitNodeCode 0 (bitNodeCode first.code second.code) ≤ root at inside
    omega
  have nodeNonzero : bitNodeCode 0 (bitNodeCode first.code second.code) ≠ 0 := by
    unfold bitNodeCode
    omega
  have nodeOdd : bitNodeCode 0 (bitNodeCode first.code second.code) % 2 = 1 := by
    unfold bitNodeCode
    omega
  have bodyOdd : bitNodeCode first.code second.code % 2 = 1 := by
    unfold bitNodeCode
    omega
  change syntaxFormula (syntaxDepthCell root
      (bitNodeCode 0 (bitNodeCode first.code second.code)) table depth) =
    ((Formula.decode (bitNodeCode 0 (bitNodeCode first.code second.code)) |>.map
      (fun formula => (formula.instantiateDepth depth root).code + 1)).getD 0)
  simp only [syntaxDepthCell, notOutside, nodeNonzero, nodeOdd,
    leftChildCode_node, rightChildCode_node, bodyOdd, ↓reduceIte]
  simp only [one_ne_zero, ↓reduceIte]
  rw [syntaxPack_formula]
  simp only [show (0 : Nat) = 0 by rfl, bodyOdd, and_self, if_true,
    firstField, secondField, decodeNode, decodeFirst, decodeSecond]
  cases firstTerm : Term.ofTree first <;>
    cases secondTerm : Term.ofTree second <;>
      simp [firstTerm, secondTerm, syntaxUnaryValue, syntaxBinaryValue,
        Formula.instantiateDepth]
  rfl

theorem syntaxDepthCell_implies_formula (root depth : Nat)
    (first second : Kafes.Sayi.Tree) (table : List (List Nat))
    (inside : depth +
      (Kafes.Sayi.Tree.node (.leaf 1) (.node first second)).code ≤ root)
    (firstRead : syntaxReadRow table first.code depth =
      syntaxDecodedCell root first.code depth)
    (secondRead : syntaxReadRow table second.code depth =
      syntaxDecodedCell root second.code depth) :
    syntaxFormula (syntaxDepthCell root
        (Kafes.Sayi.Tree.node (.leaf 1) (.node first second)).code
        table depth) =
      ((Formula.decode
        (Kafes.Sayi.Tree.node (.leaf 1) (.node first second)).code |>.map
          (fun formula => (formula.instantiateDepth depth root).code + 1)).getD 0) := by
  have children := bitNodeCode_children_lt first.code second.code
  have bodySmaller :=
    (bitNodeCode_children_lt 2 (bitNodeCode first.code second.code)).2
  have firstInside : depth + first.code ≤ root := by
    change depth + bitNodeCode 2 (bitNodeCode first.code second.code) ≤ root at inside
    omega
  have secondInside : depth + second.code ≤ root := by
    change depth + bitNodeCode 2 (bitNodeCode first.code second.code) ≤ root at inside
    omega
  have firstField : syntaxFormula (syntaxReadRow table first.code depth) =
      ((Formula.decode first.code |>.map
        (fun formula => (formula.instantiateDepth depth root).code + 1)).getD 0) := by
    rw [firstRead]
    exact (syntaxDecodedCell_fields root first.code depth firstInside).2.2
  have secondField : syntaxFormula (syntaxReadRow table second.code depth) =
      ((Formula.decode second.code |>.map
        (fun formula => (formula.instantiateDepth depth root).code + 1)).getD 0) := by
    rw [secondRead]
    exact (syntaxDecodedCell_fields root second.code depth secondInside).2.2
  have decodeFirst : Formula.decode first.code = Formula.ofTree first := by
    change Formula.ofTree (Kafes.Sayi.treeOf first.code) = _
    rw [Kafes.Sayi.treeOf_code]
  have decodeSecond : Formula.decode second.code = Formula.ofTree second := by
    change Formula.ofTree (Kafes.Sayi.treeOf second.code) = _
    rw [Kafes.Sayi.treeOf_code]
  have decodeNode : Formula.decode
      (bitNodeCode 2 (bitNodeCode first.code second.code)) =
      (do let premise ← Formula.ofTree first
          let conclusion ← Formula.ofTree second
          return Formula.implies premise conclusion) := by
    change Formula.ofTree (Kafes.Sayi.treeOf
      (Kafes.Sayi.Tree.node (.leaf 1) (.node first second)).code) = _
    rw [Kafes.Sayi.treeOf_code]
    simp only [Formula.ofTree]
    cases premise : Formula.ofTree first <;>
      cases conclusion : Formula.ofTree second <;>
        simp [premise, conclusion]
  have notOutside :
      ¬ depth + bitNodeCode 2 (bitNodeCode first.code second.code) > root := by
    change depth + bitNodeCode 2 (bitNodeCode first.code second.code) ≤ root at inside
    omega
  have nodeNonzero : bitNodeCode 2 (bitNodeCode first.code second.code) ≠ 0 := by
    unfold bitNodeCode
    omega
  have nodeOdd : bitNodeCode 2 (bitNodeCode first.code second.code) % 2 = 1 := by
    unfold bitNodeCode
    omega
  have bodyOdd : bitNodeCode first.code second.code % 2 = 1 := by
    unfold bitNodeCode
    omega
  change syntaxFormula (syntaxDepthCell root
      (bitNodeCode 2 (bitNodeCode first.code second.code)) table depth) =
    ((Formula.decode (bitNodeCode 2 (bitNodeCode first.code second.code)) |>.map
      (fun formula => (formula.instantiateDepth depth root).code + 1)).getD 0)
  simp only [syntaxDepthCell, notOutside, nodeNonzero, nodeOdd,
    leftChildCode_node, rightChildCode_node, bodyOdd, ↓reduceIte]
  simp only [one_ne_zero, ↓reduceIte]
  rw [syntaxPack_formula]
  simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) = 2 by rfl,
    false_and, ↓reduceIte, if_true,
    firstField, secondField, decodeNode, decodeFirst, decodeSecond]
  cases premise : Formula.ofTree first <;>
    cases conclusion : Formula.ofTree second <;>
      simp [premise, conclusion, syntaxUnaryValue, syntaxBinaryValue,
        Formula.instantiateDepth]
  rfl

theorem syntaxDepthCell_invalid_formula (root number depth : Nat)
    (table : List (List Nat))
    (inside : depth + number ≤ root)
    (nonzero : number ≠ 0) (odd : number % 2 = 1)
    (notEqual : ¬ (leftChildCode number = 0 ∧ rightChildCode number % 2 = 1))
    (notImplies : ¬ (leftChildCode number = 2 ∧ rightChildCode number % 2 = 1))
    (notUniversal : leftChildCode number ≠ 4)
    (invalid : Formula.decode number = none) :
    syntaxFormula (syntaxDepthCell root number table depth) =
      syntaxFormula (syntaxDecodedCell root number depth) := by
  have notOutside : ¬ depth + number > root := by omega
  have decoded : syntaxFormula (syntaxDecodedCell root number depth) = 0 := by
    rw [(syntaxDecodedCell_fields root number depth inside).2.2, invalid]
    rfl
  rw [decoded]
  simp only [syntaxDepthCell, notOutside, nonzero, odd, ↓reduceIte]
  simp only [one_ne_zero, ↓reduceIte]
  rw [syntaxPack_formula]
  simp [notEqual, notImplies, notUniversal]

theorem syntaxDepthCell_formula_sound (root number depth : Nat)
    (table : List (List Nat)) (inside : depth + number ≤ root)
    (previous : ∀ child, child < number →
      table[child]? = some (syntaxDecodedRow root child)) :
    syntaxFormula (syntaxDepthCell root number table depth) =
      syntaxFormula (syntaxDecodedCell root number depth) := by
  cases tree : Kafes.Sayi.treeOf number with
  | leaf value =>
      have coded : number = bitLeafCode value := by
        have same := tree_code_of number
        rw [tree] at same
        exact same.symm
      rw [coded]
      exact congrArg syntaxFormula (syntaxDepthCell_leaf root depth value table)
  | node first second =>
      have coded : number = (Kafes.Sayi.Tree.node first second).code := by
        have same := tree_code_of number
        rw [tree] at same
        exact same.symm
      subst number
      have codeNonzero : (Kafes.Sayi.Tree.node first second).code ≠ 0 := by
        change bitNodeCode first.code second.code ≠ 0
        unfold bitNodeCode
        omega
      have codeOdd : (Kafes.Sayi.Tree.node first second).code % 2 = 1 := by
        change bitNodeCode first.code second.code % 2 = 1
        unfold bitNodeCode
        omega
      have depthBound : depth ≤ root := by omega
      have read (child childDepth : Nat)
          (smaller : child < (Kafes.Sayi.Tree.node first second).code)
          (bounded : childDepth ≤ root) :
          syntaxReadRow table child childDepth =
            syntaxDecodedCell root child childDepth :=
        syntaxReadRow_decoded root child childDepth table
          (previous child smaller) bounded
      have invalidCase
          (notEqual : first.code ≠ 0 ∨ second.code % 2 ≠ 1)
          (notImplies : first.code ≠ 2 ∨ second.code % 2 ≠ 1)
          (notUniversal : first.code ≠ 4)
          (invalid : Formula.ofTree (.node first second) = none) :
          syntaxFormula (syntaxDepthCell root
              (Kafes.Sayi.Tree.node first second).code table depth) =
            syntaxFormula (syntaxDecodedCell root
              (Kafes.Sayi.Tree.node first second).code depth) := by
        apply syntaxDepthCell_invalid_formula root _ depth table inside
          codeNonzero codeOdd
        · change ¬ (leftChildCode (bitNodeCode first.code second.code) = 0 ∧
            rightChildCode (bitNodeCode first.code second.code) % 2 = 1)
          rw [leftChildCode_node, rightChildCode_node]
          omega
        · change ¬ (leftChildCode (bitNodeCode first.code second.code) = 2 ∧
            rightChildCode (bitNodeCode first.code second.code) % 2 = 1)
          rw [leftChildCode_node, rightChildCode_node]
          omega
        · change leftChildCode (bitNodeCode first.code second.code) ≠ 4
          rw [leftChildCode_node]
          exact notUniversal
        · change Formula.ofTree
            (Kafes.Sayi.treeOf (Kafes.Sayi.Tree.node first second).code) = none
          rw [Kafes.Sayi.treeOf_code]
          exact invalid
      cases first with
      | node left right =>
          apply invalidCase
          · left; change bitNodeCode left.code right.code ≠ 0
            unfold bitNodeCode; omega
          · left; change bitNodeCode left.code right.code ≠ 2
            unfold bitNodeCode; omega
          · change bitNodeCode left.code right.code ≠ 4
            unfold bitNodeCode; omega
          · rfl
      | leaf tag =>
          cases tag with
          | zero =>
              cases second with
              | leaf value =>
                  apply invalidCase
                  · right; change bitLeafCode value % 2 ≠ 1
                    unfold bitLeafCode; omega
                  · left; decide
                  · decide
                  · rfl
              | node head tail =>
                  have bounds := bitNodeCode_children_lt head.code tail.code
                  have bodySmaller :=
                    (bitNodeCode_children_lt 0 (bitNodeCode head.code tail.code)).2
                  have headSmaller : head.code <
                      (Kafes.Sayi.Tree.node (.leaf 0) (.node head tail)).code := by
                    change head.code < bitNodeCode 0 (bitNodeCode head.code tail.code)
                    omega
                  have tailSmaller : tail.code <
                      (Kafes.Sayi.Tree.node (.leaf 0) (.node head tail)).code := by
                    change tail.code < bitNodeCode 0 (bitNodeCode head.code tail.code)
                    omega
                  have correct := syntaxDepthCell_equal_formula root depth head tail
                    table inside (read head.code depth headSmaller depthBound)
                      (read tail.code depth tailSmaller depthBound)
                  rw [(syntaxDecodedCell_fields root _ depth inside).2.2]
                  exact correct
          | succ tag =>
              cases tag with
              | zero =>
                  cases second with
                  | leaf value =>
                      apply invalidCase
                      · left; decide
                      · right; change bitLeafCode value % 2 ≠ 1
                        unfold bitLeafCode; omega
                      · decide
                      · rfl
                  | node head tail =>
                      have bounds := bitNodeCode_children_lt head.code tail.code
                      have bodySmaller :=
                        (bitNodeCode_children_lt 2 (bitNodeCode head.code tail.code)).2
                      have headSmaller : head.code <
                          (Kafes.Sayi.Tree.node (.leaf 1) (.node head tail)).code := by
                        change head.code < bitNodeCode 2 (bitNodeCode head.code tail.code)
                        omega
                      have tailSmaller : tail.code <
                          (Kafes.Sayi.Tree.node (.leaf 1) (.node head tail)).code := by
                        change tail.code < bitNodeCode 2 (bitNodeCode head.code tail.code)
                        omega
                      rw [(syntaxDecodedCell_fields root _ depth inside).2.2]
                      exact syntaxDepthCell_implies_formula root depth head tail
                        table inside (read head.code depth headSmaller depthBound)
                          (read tail.code depth tailSmaller depthBound)
              | succ tag =>
                  cases tag with
                  | zero =>
                      have bodySmaller :=
                        (bitNodeCode_children_lt 4 second.code).2
                      have bounded : depth + 1 ≤ root := by
                        change depth + bitNodeCode 4 second.code ≤ root at inside
                        omega
                      rw [(syntaxDecodedCell_fields root _ depth inside).2.2]
                      exact syntaxDepthCell_universal_formula root depth second
                        table inside (read second.code (depth + 1)
                          (by change second.code < bitNodeCode 4 second.code
                              exact bodySmaller) (by omega))
                  | succ tag =>
                      apply invalidCase
                      · left; change bitLeafCode (tag + 3) ≠ 0
                        unfold bitLeafCode; omega
                      · left; change bitLeafCode (tag + 3) ≠ 2
                        unfold bitLeafCode; omega
                      · change bitLeafCode (tag + 3) ≠ 4
                        unfold bitLeafCode; omega
                      · rfl

theorem syntaxDepthCell_bound_term (root depth index : Nat)
    (table : List (List Nat))
    (inside : depth +
      (Kafes.Sayi.Tree.node (.leaf 0) (.leaf index)).code ≤ root) :
    syntaxTerm (syntaxDepthCell root
        (Kafes.Sayi.Tree.node (.leaf 0) (.leaf index)).code table depth) =
      ((Term.decode (Kafes.Sayi.Tree.node (.leaf 0) (.leaf index)).code |>.map
        (fun term => (term.instantiateDepth depth root).code + 1)).getD 0) := by
  have decoded : Term.decode (bitNodeCode 0 (bitLeafCode index)) =
      some (.bound index) := by
    change Term.ofTree (Kafes.Sayi.treeOf
      (Kafes.Sayi.Tree.node (.leaf 0) (.leaf index)).code) = _
    rw [Kafes.Sayi.treeOf_code]
    rfl
  have notOutside : ¬ depth + bitNodeCode 0 (bitLeafCode index) > root := by
    change depth + bitNodeCode 0 (bitLeafCode index) ≤ root at inside
    omega
  have nodeNonzero : bitNodeCode 0 (bitLeafCode index) ≠ 0 := by
    unfold bitNodeCode
    omega
  have nodeOdd : bitNodeCode 0 (bitLeafCode index) % 2 = 1 := by
    unfold bitNodeCode
    omega
  have leafEven : bitLeafCode index % 2 = 0 := by
    unfold bitLeafCode
    omega
  change syntaxTerm (syntaxDepthCell root
      (bitNodeCode 0 (bitLeafCode index)) table depth) =
    ((Term.decode (bitNodeCode 0 (bitLeafCode index)) |>.map
      (fun term => (term.instantiateDepth depth root).code + 1)).getD 0)
  simp only [syntaxDepthCell, notOutside, nodeNonzero, nodeOdd,
    leftChildCode_node, rightChildCode_node, leafEven, ↓reduceIte]
  simp only [one_ne_zero, ↓reduceIte]
  rw [syntaxPack_term]
  have leafIndex : bitLeafCode index / 2 = index := by
    unfold bitLeafCode
    omega
  simpa only [true_and, ↓reduceIte, leafIndex,
    decoded, Option.map_some, Option.getD_some] using
    congrArg (· + 1) (boundDepthCode_correct root depth index)

theorem syntaxDepthCell_successor_term (root depth : Nat)
    (body : Kafes.Sayi.Tree) (table : List (List Nat))
    (inside : depth + (Kafes.Sayi.Tree.node (.leaf 1) body).code ≤ root)
    (bodyRead : syntaxReadRow table body.code depth =
      syntaxDecodedCell root body.code depth) :
    syntaxTerm (syntaxDepthCell root
        (Kafes.Sayi.Tree.node (.leaf 1) body).code table depth) =
      ((Term.decode (Kafes.Sayi.Tree.node (.leaf 1) body).code |>.map
        (fun term => (term.instantiateDepth depth root).code + 1)).getD 0) := by
  have bodyInside : depth + body.code ≤ root := by
    have smaller := (bitNodeCode_children_lt 2 body.code).2
    change depth + bitNodeCode 2 body.code ≤ root at inside
    omega
  have bodyField : syntaxTerm (syntaxReadRow table body.code depth) =
      ((Term.decode body.code |>.map
        (fun term => (term.instantiateDepth depth root).code + 1)).getD 0) := by
    rw [bodyRead]
    exact (syntaxDecodedCell_fields root body.code depth bodyInside).1
  have decodeBody : Term.decode body.code = Term.ofTree body := by
    change Term.ofTree (Kafes.Sayi.treeOf body.code) = _
    rw [Kafes.Sayi.treeOf_code]
  have decodeNode : Term.decode (bitNodeCode 2 body.code) =
      (Term.ofTree body).map Term.successor := by
    change Term.ofTree (Kafes.Sayi.treeOf
      (Kafes.Sayi.Tree.node (.leaf 1) body).code) = _
    rw [Kafes.Sayi.treeOf_code]
    rfl
  have notOutside : ¬ depth + bitNodeCode 2 body.code > root := by
    change depth + bitNodeCode 2 body.code ≤ root at inside
    omega
  have nodeNonzero : bitNodeCode 2 body.code ≠ 0 := by
    unfold bitNodeCode
    omega
  have nodeOdd : bitNodeCode 2 body.code % 2 = 1 := by
    unfold bitNodeCode
    omega
  change syntaxTerm (syntaxDepthCell root (bitNodeCode 2 body.code) table depth) =
    ((Term.decode (bitNodeCode 2 body.code) |>.map
      (fun term => (term.instantiateDepth depth root).code + 1)).getD 0)
  simp only [syntaxDepthCell, notOutside, nodeNonzero, nodeOdd,
    leftChildCode_node, rightChildCode_node, ↓reduceIte]
  simp only [one_ne_zero, ↓reduceIte]
  rw [syntaxPack_term]
  simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) = 2 by rfl,
    false_and, ↓reduceIte, if_true, bodyField, decodeNode, decodeBody]
  cases decoded : Term.ofTree body with
  | none => simp [syntaxUnaryValue]
  | some term =>
      simp [Term.instantiateDepth, syntaxUnaryValue]
      rfl

theorem syntaxDepthCell_add_term (root depth : Nat)
    (first second : Kafes.Sayi.Tree) (table : List (List Nat))
    (inside : depth +
      (Kafes.Sayi.Tree.node (.leaf 2) (.node first second)).code ≤ root)
    (firstRead : syntaxReadRow table first.code depth =
      syntaxDecodedCell root first.code depth)
    (secondRead : syntaxReadRow table second.code depth =
      syntaxDecodedCell root second.code depth) :
    syntaxTerm (syntaxDepthCell root
        (Kafes.Sayi.Tree.node (.leaf 2) (.node first second)).code
        table depth) =
      ((Term.decode
        (Kafes.Sayi.Tree.node (.leaf 2) (.node first second)).code |>.map
          (fun term => (term.instantiateDepth depth root).code + 1)).getD 0) := by
  have firstInside : depth + first.code ≤ root := by
    have smaller := (bitNodeCode_children_lt first.code second.code).1
    have bodySmaller :=
      (bitNodeCode_children_lt 4 (bitNodeCode first.code second.code)).2
    change depth + bitNodeCode 4 (bitNodeCode first.code second.code) ≤ root at inside
    omega
  have secondInside : depth + second.code ≤ root := by
    have smaller := (bitNodeCode_children_lt first.code second.code).2
    have bodySmaller :=
      (bitNodeCode_children_lt 4 (bitNodeCode first.code second.code)).2
    change depth + bitNodeCode 4 (bitNodeCode first.code second.code) ≤ root at inside
    omega
  have firstField : syntaxTerm (syntaxReadRow table first.code depth) =
      ((Term.decode first.code |>.map
        (fun term => (term.instantiateDepth depth root).code + 1)).getD 0) := by
    rw [firstRead]
    exact (syntaxDecodedCell_fields root first.code depth firstInside).1
  have secondField : syntaxTerm (syntaxReadRow table second.code depth) =
      ((Term.decode second.code |>.map
        (fun term => (term.instantiateDepth depth root).code + 1)).getD 0) := by
    rw [secondRead]
    exact (syntaxDecodedCell_fields root second.code depth secondInside).1
  have decodeFirst : Term.decode first.code = Term.ofTree first := by
    change Term.ofTree (Kafes.Sayi.treeOf first.code) = _
    rw [Kafes.Sayi.treeOf_code]
  have decodeSecond : Term.decode second.code = Term.ofTree second := by
    change Term.ofTree (Kafes.Sayi.treeOf second.code) = _
    rw [Kafes.Sayi.treeOf_code]
  have decodeNode : Term.decode
      (bitNodeCode 4 (bitNodeCode first.code second.code)) =
      (do let firstTerm ← Term.ofTree first
          let secondTerm ← Term.ofTree second
          return Term.add firstTerm secondTerm) := by
    change Term.ofTree (Kafes.Sayi.treeOf
      (Kafes.Sayi.Tree.node (.leaf 2) (.node first second)).code) = _
    rw [Kafes.Sayi.treeOf_code]
    simp only [Term.ofTree]
    cases firstTerm : Term.ofTree first <;>
      cases secondTerm : Term.ofTree second <;>
        simp [firstTerm, secondTerm]
  have notOutside :
      ¬ depth + bitNodeCode 4 (bitNodeCode first.code second.code) > root := by
    change depth + bitNodeCode 4 (bitNodeCode first.code second.code) ≤ root at inside
    omega
  have nodeNonzero : bitNodeCode 4 (bitNodeCode first.code second.code) ≠ 0 := by
    unfold bitNodeCode
    omega
  have nodeOdd : bitNodeCode 4 (bitNodeCode first.code second.code) % 2 = 1 := by
    unfold bitNodeCode
    omega
  have bodyOdd : bitNodeCode first.code second.code % 2 = 1 := by
    unfold bitNodeCode
    omega
  change syntaxTerm (syntaxDepthCell root
      (bitNodeCode 4 (bitNodeCode first.code second.code)) table depth) =
    ((Term.decode (bitNodeCode 4 (bitNodeCode first.code second.code)) |>.map
      (fun term => (term.instantiateDepth depth root).code + 1)).getD 0)
  simp only [syntaxDepthCell, notOutside, nodeNonzero, nodeOdd,
    leftChildCode_node, rightChildCode_node, bodyOdd, ↓reduceIte]
  simp only [one_ne_zero, ↓reduceIte]
  rw [syntaxPack_term]
  simp only [show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 2 by decide,
    show (4 : Nat) = 4 by rfl, false_and, ↓reduceIte, if_true,
    firstField, secondField, decodeNode, decodeFirst, decodeSecond]
  cases firstTerm : Term.ofTree first <;>
    cases secondTerm : Term.ofTree second <;>
      simp [firstTerm, secondTerm, syntaxUnaryValue, syntaxBinaryValue,
        Term.instantiateDepth]
  rfl

theorem syntaxDepthCell_multiply_term (root depth : Nat)
    (first second : Kafes.Sayi.Tree) (table : List (List Nat))
    (inside : depth +
      (Kafes.Sayi.Tree.node (.leaf 3) (.node first second)).code ≤ root)
    (firstRead : syntaxReadRow table first.code depth =
      syntaxDecodedCell root first.code depth)
    (secondRead : syntaxReadRow table second.code depth =
      syntaxDecodedCell root second.code depth) :
    syntaxTerm (syntaxDepthCell root
        (Kafes.Sayi.Tree.node (.leaf 3) (.node first second)).code
        table depth) =
      ((Term.decode
        (Kafes.Sayi.Tree.node (.leaf 3) (.node first second)).code |>.map
          (fun term => (term.instantiateDepth depth root).code + 1)).getD 0) := by
  have firstInside : depth + first.code ≤ root := by
    have smaller := (bitNodeCode_children_lt first.code second.code).1
    have bodySmaller :=
      (bitNodeCode_children_lt 6 (bitNodeCode first.code second.code)).2
    change depth + bitNodeCode 6 (bitNodeCode first.code second.code) ≤ root at inside
    omega
  have secondInside : depth + second.code ≤ root := by
    have smaller := (bitNodeCode_children_lt first.code second.code).2
    have bodySmaller :=
      (bitNodeCode_children_lt 6 (bitNodeCode first.code second.code)).2
    change depth + bitNodeCode 6 (bitNodeCode first.code second.code) ≤ root at inside
    omega
  have firstField : syntaxTerm (syntaxReadRow table first.code depth) =
      ((Term.decode first.code |>.map
        (fun term => (term.instantiateDepth depth root).code + 1)).getD 0) := by
    rw [firstRead]
    exact (syntaxDecodedCell_fields root first.code depth firstInside).1
  have secondField : syntaxTerm (syntaxReadRow table second.code depth) =
      ((Term.decode second.code |>.map
        (fun term => (term.instantiateDepth depth root).code + 1)).getD 0) := by
    rw [secondRead]
    exact (syntaxDecodedCell_fields root second.code depth secondInside).1
  have decodeFirst : Term.decode first.code = Term.ofTree first := by
    change Term.ofTree (Kafes.Sayi.treeOf first.code) = _
    rw [Kafes.Sayi.treeOf_code]
  have decodeSecond : Term.decode second.code = Term.ofTree second := by
    change Term.ofTree (Kafes.Sayi.treeOf second.code) = _
    rw [Kafes.Sayi.treeOf_code]
  have decodeNode : Term.decode
      (bitNodeCode 6 (bitNodeCode first.code second.code)) =
      (do let firstTerm ← Term.ofTree first
          let secondTerm ← Term.ofTree second
          return Term.multiply firstTerm secondTerm) := by
    change Term.ofTree (Kafes.Sayi.treeOf
      (Kafes.Sayi.Tree.node (.leaf 3) (.node first second)).code) = _
    rw [Kafes.Sayi.treeOf_code]
    simp only [Term.ofTree]
    cases firstTerm : Term.ofTree first <;>
      cases secondTerm : Term.ofTree second <;>
        simp [firstTerm, secondTerm]
  have notOutside :
      ¬ depth + bitNodeCode 6 (bitNodeCode first.code second.code) > root := by
    change depth + bitNodeCode 6 (bitNodeCode first.code second.code) ≤ root at inside
    omega
  have nodeNonzero : bitNodeCode 6 (bitNodeCode first.code second.code) ≠ 0 := by
    unfold bitNodeCode
    omega
  have nodeOdd : bitNodeCode 6 (bitNodeCode first.code second.code) % 2 = 1 := by
    unfold bitNodeCode
    omega
  have bodyOdd : bitNodeCode first.code second.code % 2 = 1 := by
    unfold bitNodeCode
    omega
  change syntaxTerm (syntaxDepthCell root
      (bitNodeCode 6 (bitNodeCode first.code second.code)) table depth) =
    ((Term.decode (bitNodeCode 6 (bitNodeCode first.code second.code)) |>.map
      (fun term => (term.instantiateDepth depth root).code + 1)).getD 0)
  simp only [syntaxDepthCell, notOutside, nodeNonzero, nodeOdd,
    leftChildCode_node, rightChildCode_node, bodyOdd, ↓reduceIte]
  simp only [one_ne_zero, ↓reduceIte]
  rw [syntaxPack_term]
  simp only [show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 2 by decide,
    show (6 : Nat) ≠ 4 by decide, false_and, ↓reduceIte,
    firstField, secondField, decodeNode, decodeFirst, decodeSecond]
  cases firstTerm : Term.ofTree first <;>
    cases secondTerm : Term.ofTree second <;>
      simp [firstTerm, secondTerm, syntaxUnaryValue, syntaxBinaryValue,
        Term.instantiateDepth]
  rfl
theorem prCodeArgs_decode_code_right :
    ∀ number, (∀ function, PRCode.decode number = some function →
      function.code = number) ∧
      (∀ arguments, PRArgs.decode number = some arguments →
        arguments.code = number) := by
  intro number
  induction number using Nat.strongRecOn with
  | ind number hypothesis =>
      have earlierCode (tree : Kafes.Sayi.Tree) (smaller : tree.code < number)
          (function : PRCode) (decoded : PRCode.ofTree tree = some function) :
          function.code = tree.code := by
        apply (hypothesis tree.code smaller).1 function
        change PRCode.ofTree (Kafes.Sayi.treeOf tree.code) = some function
        rw [Kafes.Sayi.treeOf_code]
        exact decoded
      have earlierArgs (tree : Kafes.Sayi.Tree) (smaller : tree.code < number)
          (arguments : PRArgs) (decoded : PRArgs.ofTree tree = some arguments) :
          arguments.code = tree.code := by
        apply (hypothesis tree.code smaller).2 arguments
        change PRArgs.ofTree (Kafes.Sayi.treeOf tree.code) = some arguments
        rw [Kafes.Sayi.treeOf_code]
        exact decoded
      have codeTree (function : PRCode) : function.toTree.code = function.code := rfl
      have argsTree (arguments : PRArgs) : arguments.toTree.code = arguments.code := rfl
      have coded := tree_code_of number
      cases tree : Kafes.Sayi.treeOf number with
      | leaf value =>
          rw [tree] at coded
          constructor
          · intro function decoded
            change PRCode.ofTree (Kafes.Sayi.treeOf number) = some function at decoded
            rw [tree] at decoded
            cases value with
            | zero =>
                simp only [PRCode.ofTree, Option.some.injEq] at decoded
                subst function
                change (PRCode.toTree .successor).code = number
                simpa [PRCode.toTree, Kafes.Sayi.Tree.code] using coded
            | succ value => simp [PRCode.ofTree] at decoded
          · intro arguments decoded
            change PRArgs.ofTree (Kafes.Sayi.treeOf number) = some arguments at decoded
            rw [tree] at decoded
            cases value with
            | zero =>
                simp only [PRArgs.ofTree, Option.some.injEq] at decoded
                subst arguments
                change (PRArgs.toTree .nil).code = number
                simpa [PRArgs.toTree, Kafes.Sayi.Tree.code] using coded
            | succ value => simp [PRArgs.ofTree] at decoded
      | node first second =>
          rw [tree] at coded
          have children := bitNodeCode_children_lt first.code second.code
          have firstSmall : first.code < number := by
            change (Kafes.Sayi.Tree.node first second).code = number at coded
            rw [← coded]
            exact children.1
          have secondSmall : second.code < number := by
            change (Kafes.Sayi.Tree.node first second).code = number at coded
            rw [← coded]
            exact children.2
          constructor
          · intro function decoded
            change PRCode.ofTree (Kafes.Sayi.treeOf number) = some function at decoded
            rw [tree] at decoded
            cases first with
            | node left right => simp [PRCode.ofTree] at decoded
            | leaf tag =>
                cases tag with
                | zero =>
                    cases second with
                    | node left right => simp [PRCode.ofTree] at decoded
                    | leaf arity =>
                        simp only [PRCode.ofTree, Option.some.injEq] at decoded
                        subst function
                        change (Kafes.Sayi.Tree.node (.leaf 0) (.leaf arity)).code = number
                        exact coded
                | succ tag =>
                    cases tag with
                    | zero =>
                        cases second with
                        | leaf value => simp [PRCode.ofTree] at decoded
                        | node left right =>
                            cases left with
                            | node head tail => simp [PRCode.ofTree] at decoded
                            | leaf arity =>
                                cases right with
                                | node head tail => simp [PRCode.ofTree] at decoded
                                | leaf index =>
                                    change some (PRCode.projection arity index) =
                                      some function at decoded
                                    have projection : function = .projection arity index :=
                                      (Option.some.inj decoded).symm
                                    rw [projection]
                                    change (Kafes.Sayi.Tree.node (.leaf 1)
                                      (.node (.leaf arity) (.leaf index))).code = number
                                    exact coded
                    | succ tag =>
                        cases tag with
                        | zero =>
                            cases second with
                            | leaf value => simp [PRCode.ofTree] at decoded
                            | node outer tail =>
                                cases tail with
                                | leaf value => simp [PRCode.ofTree] at decoded
                                | node inners arityNode =>
                                    cases arityNode with
                                    | node left right => simp [PRCode.ofTree] at decoded
                                    | leaf arity =>
                                        cases outerResult : PRCode.ofTree outer <;>
                                          cases innerResult : PRArgs.ofTree inners <;>
                                            simp [PRCode.ofTree, outerResult,
                                              innerResult] at decoded
                                        subst function
                                        have smaller :=
                                          prSyntaxComposite_children_lt 2 outer inners arity
                                        have outerCode := earlierCode outer (by
                                          rw [← coded]
                                          exact smaller.1) _ outerResult
                                        have innerCode := earlierArgs inners (by
                                          rw [← coded]
                                          exact smaller.2) _ innerResult
                                        change (Kafes.Sayi.Tree.node (.leaf 2)
                                          (.node _ (.node _ (.leaf arity)))).code = number
                                        simpa only [Kafes.Sayi.Tree.code, codeTree,
                                          argsTree, outerCode, innerCode] using coded
                        | succ tag =>
                            cases tag with
                            | zero =>
                                cases second with
                                | leaf value => simp [PRCode.ofTree] at decoded
                                | node base tail =>
                                    cases tail with
                                    | leaf value => simp [PRCode.ofTree] at decoded
                                    | node step arityNode =>
                                        cases arityNode with
                                        | node left right => simp [PRCode.ofTree] at decoded
                                        | leaf arity =>
                                            cases baseResult : PRCode.ofTree base <;>
                                              cases stepResult : PRCode.ofTree step <;>
                                                simp [PRCode.ofTree, baseResult,
                                                  stepResult] at decoded
                                            subst function
                                            have smaller :=
                                              prSyntaxComposite_children_lt 3 base step arity
                                            have baseCode := earlierCode base (by
                                              rw [← coded]
                                              exact smaller.1) _ baseResult
                                            have stepCode := earlierCode step (by
                                              rw [← coded]
                                              exact smaller.2) _ stepResult
                                            change (Kafes.Sayi.Tree.node (.leaf 3)
                                              (.node _ (.node _ (.leaf arity)))).code = number
                                            simpa only [Kafes.Sayi.Tree.code, codeTree,
                                              baseCode, stepCode] using coded
                            | succ tag => simp [PRCode.ofTree] at decoded
          · intro arguments decoded
            change PRArgs.ofTree (Kafes.Sayi.treeOf number) = some arguments at decoded
            rw [tree] at decoded
            cases headResult : PRCode.ofTree first <;>
              cases tailResult : PRArgs.ofTree second <;>
                simp [PRArgs.ofTree, headResult, tailResult] at decoded
            subst arguments
            have firstCode := earlierCode first firstSmall _ headResult
            have secondCode := earlierArgs second secondSmall _ tailResult
            change (Kafes.Sayi.Tree.node _ _).code = number
            simpa only [Kafes.Sayi.Tree.code, codeTree, argsTree,
              firstCode, secondCode] using coded
theorem syntaxDepthCell_call_term (root depth : Nat)
    (functionTree argumentsTree : Kafes.Sayi.Tree) (table : List (List Nat))
    (inside : depth +
      (Kafes.Sayi.Tree.node (.leaf 4) (.node functionTree argumentsTree)).code ≤ root)
    (argumentsRead : syntaxReadRow table argumentsTree.code depth =
      syntaxDecodedCell root argumentsTree.code depth) :
    syntaxTerm (syntaxDepthCell root
        (Kafes.Sayi.Tree.node (.leaf 4) (.node functionTree argumentsTree)).code
        table depth) =
      ((Term.decode
        (Kafes.Sayi.Tree.node (.leaf 4) (.node functionTree argumentsTree)).code |>.map
          (fun term => (term.instantiateDepth depth root).code + 1)).getD 0) := by
  have argumentsInside : depth + argumentsTree.code ≤ root := by
    have smaller := (bitNodeCode_children_lt functionTree.code argumentsTree.code).2
    have bodySmaller :=
      (bitNodeCode_children_lt 8
        (bitNodeCode functionTree.code argumentsTree.code)).2
    change depth + bitNodeCode 8
      (bitNodeCode functionTree.code argumentsTree.code) ≤ root at inside
    omega
  have argumentsField :
      syntaxArguments (syntaxReadRow table argumentsTree.code depth) =
        ((TermArgs.decode argumentsTree.code |>.map
          (fun arguments => (arguments.instantiateDepth depth root).code + 1)).getD 0) := by
    rw [argumentsRead]
    exact (syntaxDecodedCell_fields root argumentsTree.code depth argumentsInside).2.1
  have decodeFunction : PRCode.decode functionTree.code =
      PRCode.ofTree functionTree := by
    change PRCode.ofTree (Kafes.Sayi.treeOf functionTree.code) = _
    rw [Kafes.Sayi.treeOf_code]
  have decodeArguments : TermArgs.decode argumentsTree.code =
      TermArgs.ofTree argumentsTree := by
    change TermArgs.ofTree (Kafes.Sayi.treeOf argumentsTree.code) = _
    rw [Kafes.Sayi.treeOf_code]
  have decodeNode : Term.decode
      (bitNodeCode 8 (bitNodeCode functionTree.code argumentsTree.code)) =
      (do let function ← PRCode.ofTree functionTree
          let arguments ← TermArgs.ofTree argumentsTree
          return Term.call function arguments) := by
    change Term.ofTree (Kafes.Sayi.treeOf
      (Kafes.Sayi.Tree.node (.leaf 4)
        (.node functionTree argumentsTree)).code) = _
    rw [Kafes.Sayi.treeOf_code]
    simp only [Term.ofTree]
    cases functionDecoded : PRCode.ofTree functionTree <;>
      cases argumentsDecoded : TermArgs.ofTree argumentsTree <;>
        simp [functionDecoded, argumentsDecoded]
  have notOutside : ¬ depth +
      bitNodeCode 8 (bitNodeCode functionTree.code argumentsTree.code) > root := by
    change depth + bitNodeCode 8
      (bitNodeCode functionTree.code argumentsTree.code) ≤ root at inside
    omega
  have nodeNonzero :
      bitNodeCode 8 (bitNodeCode functionTree.code argumentsTree.code) ≠ 0 := by
    unfold bitNodeCode
    omega
  have nodeOdd :
      bitNodeCode 8 (bitNodeCode functionTree.code argumentsTree.code) % 2 = 1 := by
    unfold bitNodeCode
    omega
  have bodyOdd : bitNodeCode functionTree.code argumentsTree.code % 2 = 1 := by
    unfold bitNodeCode
    omega
  change syntaxTerm (syntaxDepthCell root
      (bitNodeCode 8 (bitNodeCode functionTree.code argumentsTree.code))
      table depth) =
    ((Term.decode (bitNodeCode 8
      (bitNodeCode functionTree.code argumentsTree.code)) |>.map
      (fun term => (term.instantiateDepth depth root).code + 1)).getD 0)
  simp only [syntaxDepthCell, notOutside, nodeNonzero, nodeOdd,
    leftChildCode_node, rightChildCode_node, bodyOdd, ↓reduceIte]
  simp only [one_ne_zero, ↓reduceIte]
  rw [syntaxPack_term]
  simp only [show (8 : Nat) ≠ 0 by decide, show (8 : Nat) ≠ 2 by decide,
    show (8 : Nat) ≠ 4 by decide, show (8 : Nat) ≠ 6 by decide,
    false_and, ↓reduceIte, argumentsField, decodeNode, decodeArguments]
  cases functionDecoded : PRCode.ofTree functionTree with
  | none =>
      have invalid : prSyntaxNumeric functionTree.code % 2 ≠ 1 := by
        intro valid
        have codeValid := (prSyntaxNumeric_codeFlag _).mp valid
        simp [decodeFunction, functionDecoded] at codeValid
      simp [invalid, functionDecoded, syntaxBinaryValue, syntaxUnaryValue]
  | some function =>
      have valid : prSyntaxNumeric functionTree.code % 2 = 1 :=
        (prSyntaxNumeric_codeFlag _).2 (by simp [decodeFunction, functionDecoded])
      have functionCode : function.code = functionTree.code :=
        (prCodeArgs_decode_code_right functionTree.code).1 function
          (decodeFunction.trans functionDecoded)
      cases argumentsDecoded : TermArgs.ofTree argumentsTree with
      | none => simp [valid, functionDecoded, argumentsDecoded,
          syntaxBinaryValue, syntaxUnaryValue]
      | some arguments =>
          simp [valid, functionDecoded, argumentsDecoded,
            syntaxBinaryValue, syntaxUnaryValue, Term.instantiateDepth]
          change bitNodeCode 8 (bitNodeCode functionTree.code
              (TermArgs.instantiateDepth depth root arguments).code) =
            bitNodeCode 8 (bitNodeCode function.code
              (TermArgs.instantiateDepth depth root arguments).code)
          rw [functionCode]
theorem syntaxDepthCell_invalid_term (root number depth : Nat)
    (table : List (List Nat))
    (inside : depth + number ≤ root)
    (nonzero : number ≠ 0) (odd : number % 2 = 1)
    (notBound : ¬ (leftChildCode number = 0 ∧ rightChildCode number % 2 = 0))
    (notSuccessor : leftChildCode number ≠ 2)
    (notAdd : ¬ (leftChildCode number = 4 ∧ rightChildCode number % 2 = 1))
    (notMultiply : ¬ (leftChildCode number = 6 ∧ rightChildCode number % 2 = 1))
    (notCall : ¬ (leftChildCode number = 8 ∧ rightChildCode number % 2 = 1 ∧
      prSyntaxNumeric (leftChildCode (rightChildCode number)) % 2 = 1))
    (invalid : Term.decode number = none) :
    syntaxTerm (syntaxDepthCell root number table depth) =
      syntaxTerm (syntaxDecodedCell root number depth) := by
  have notOutside : ¬ depth + number > root := by omega
  have decoded : syntaxTerm (syntaxDecodedCell root number depth) = 0 := by
    rw [(syntaxDecodedCell_fields root number depth inside).1, invalid]
    rfl
  rw [decoded]
  simp only [syntaxDepthCell, notOutside, nonzero, odd, ↓reduceIte]
  simp only [one_ne_zero, ↓reduceIte]
  rw [syntaxPack_term]
  simp [notBound, notSuccessor, notAdd, notMultiply, notCall]
theorem syntaxDepthCell_term_sound (root number depth : Nat)
    (table : List (List Nat)) (inside : depth + number ≤ root)
    (previous : ∀ child, child < number →
      table[child]? = some (syntaxDecodedRow root child)) :
    syntaxTerm (syntaxDepthCell root number table depth) =
      syntaxTerm (syntaxDecodedCell root number depth) := by
  cases tree : Kafes.Sayi.treeOf number with
  | leaf value =>
      have coded : number = bitLeafCode value := by
        have same := tree_code_of number
        rw [tree] at same
        exact same.symm
      rw [coded]
      exact congrArg syntaxTerm (syntaxDepthCell_leaf root depth value table)
  | node first second =>
      have coded : number = (Kafes.Sayi.Tree.node first second).code := by
        have same := tree_code_of number
        rw [tree] at same
        exact same.symm
      subst number
      have codeNonzero : (Kafes.Sayi.Tree.node first second).code ≠ 0 := by
        change bitNodeCode first.code second.code ≠ 0
        unfold bitNodeCode
        omega
      have codeOdd : (Kafes.Sayi.Tree.node first second).code % 2 = 1 := by
        change bitNodeCode first.code second.code % 2 = 1
        unfold bitNodeCode
        omega
      have depthBound : depth ≤ root := by omega
      have read (child : Nat)
          (smaller : child < (Kafes.Sayi.Tree.node first second).code) :
          syntaxReadRow table child depth =
            syntaxDecodedCell root child depth :=
        syntaxReadRow_decoded root child depth table
          (previous child smaller) depthBound
      have binarySmaller (tag : Nat) (head tail : Kafes.Sayi.Tree) :
          head.code < bitNodeCode tag (bitNodeCode head.code tail.code) ∧
          tail.code < bitNodeCode tag (bitNodeCode head.code tail.code) := by
        have children := bitNodeCode_children_lt head.code tail.code
        have body := (bitNodeCode_children_lt tag
          (bitNodeCode head.code tail.code)).2
        exact ⟨children.1.trans body, children.2.trans body⟩
      have invalidCase
          (notBound : first.code ≠ 0 ∨ second.code % 2 ≠ 0)
          (notSuccessor : first.code ≠ 2)
          (notAdd : first.code ≠ 4 ∨ second.code % 2 ≠ 1)
          (notMultiply : first.code ≠ 6 ∨ second.code % 2 ≠ 1)
          (notCall : first.code ≠ 8 ∨ second.code % 2 ≠ 1 ∨
            prSyntaxNumeric (leftChildCode second.code) % 2 ≠ 1)
          (invalid : Term.ofTree (.node first second) = none) :
          syntaxTerm (syntaxDepthCell root
              (Kafes.Sayi.Tree.node first second).code table depth) =
            syntaxTerm (syntaxDecodedCell root
              (Kafes.Sayi.Tree.node first second).code depth) := by
        apply syntaxDepthCell_invalid_term root _ depth table inside
          codeNonzero codeOdd
        · change ¬ (leftChildCode (bitNodeCode first.code second.code) = 0 ∧
            rightChildCode (bitNodeCode first.code second.code) % 2 = 0)
          rw [leftChildCode_node, rightChildCode_node]
          omega
        · change leftChildCode (bitNodeCode first.code second.code) ≠ 2
          rw [leftChildCode_node]
          exact notSuccessor
        · change ¬ (leftChildCode (bitNodeCode first.code second.code) = 4 ∧
            rightChildCode (bitNodeCode first.code second.code) % 2 = 1)
          rw [leftChildCode_node, rightChildCode_node]
          omega
        · change ¬ (leftChildCode (bitNodeCode first.code second.code) = 6 ∧
            rightChildCode (bitNodeCode first.code second.code) % 2 = 1)
          rw [leftChildCode_node, rightChildCode_node]
          omega
        · change ¬ (leftChildCode (bitNodeCode first.code second.code) = 8 ∧
            rightChildCode (bitNodeCode first.code second.code) % 2 = 1 ∧
            prSyntaxNumeric
              (leftChildCode (rightChildCode
                (bitNodeCode first.code second.code))) % 2 = 1)
          rw [leftChildCode_node, rightChildCode_node]
          omega
        · change Term.ofTree
            (Kafes.Sayi.treeOf (Kafes.Sayi.Tree.node first second).code) = none
          rw [Kafes.Sayi.treeOf_code]
          exact invalid
      cases first with
      | node left right =>
          have oddLabel : bitNodeCode left.code right.code % 2 = 1 := by
            unfold bitNodeCode
            omega
          apply invalidCase
          · left; change bitNodeCode left.code right.code ≠ 0; omega
          · change bitNodeCode left.code right.code ≠ 2; omega
          · left; change bitNodeCode left.code right.code ≠ 4; omega
          · left; change bitNodeCode left.code right.code ≠ 6; omega
          · left; change bitNodeCode left.code right.code ≠ 8; omega
          · rfl
      | leaf tag =>
          cases tag with
          | zero =>
              cases second with
              | leaf index =>
                  rw [(syntaxDecodedCell_fields root _ depth inside).1]
                  exact syntaxDepthCell_bound_term root depth index table inside
              | node head tail =>
                  apply invalidCase
                  · right; change bitNodeCode head.code tail.code % 2 ≠ 0
                    unfold bitNodeCode; omega
                  · decide
                  · left; decide
                  · left; decide
                  · left; decide
                  · rfl
          | succ tag =>
              cases tag with
              | zero =>
                  have bodySmaller :=
                    (bitNodeCode_children_lt 2 second.code).2
                  rw [(syntaxDecodedCell_fields root _ depth inside).1]
                  exact syntaxDepthCell_successor_term root depth second table inside
                    (read second.code (by
                      change second.code < bitNodeCode 2 second.code
                      exact bodySmaller))
              | succ tag =>
                  cases tag with
                  | zero =>
                      cases second with
                      | leaf value =>
                          apply invalidCase
                          · left; decide
                          · decide
                          · right; change bitLeafCode value % 2 ≠ 1
                            unfold bitLeafCode; omega
                          · left; decide
                          · left; decide
                          · rfl
                      | node head tail =>
                          have smaller := binarySmaller 4 head tail
                          rw [(syntaxDecodedCell_fields root _ depth inside).1]
                          exact syntaxDepthCell_add_term root depth head tail table inside
                            (read head.code (by
                              change head.code < bitNodeCode 4
                                (bitNodeCode head.code tail.code)
                              exact smaller.1))
                            (read tail.code (by
                              change tail.code < bitNodeCode 4
                                (bitNodeCode head.code tail.code)
                              exact smaller.2))
                  | succ tag =>
                      cases tag with
                      | zero =>
                          cases second with
                          | leaf value =>
                              apply invalidCase
                              · left; decide
                              · decide
                              · left; decide
                              · right; change bitLeafCode value % 2 ≠ 1
                                unfold bitLeafCode; omega
                              · left; decide
                              · rfl
                          | node head tail =>
                              have smaller := binarySmaller 6 head tail
                              rw [(syntaxDecodedCell_fields root _ depth inside).1]
                              exact syntaxDepthCell_multiply_term root depth head tail
                                table inside
                                (read head.code (by
                                  change head.code < bitNodeCode 6
                                    (bitNodeCode head.code tail.code)
                                  exact smaller.1))
                                (read tail.code (by
                                  change tail.code < bitNodeCode 6
                                    (bitNodeCode head.code tail.code)
                                  exact smaller.2))
                      | succ tag =>
                          cases tag with
                          | zero =>
                              cases second with
                              | leaf value =>
                                  apply invalidCase
                                  · left; decide
                                  · decide
                                  · left; decide
                                  · left; decide
                                  · right; left
                                    change bitLeafCode value % 2 ≠ 1
                                    unfold bitLeafCode; omega
                                  · rfl
                              | node functionTree argumentsTree =>
                                  have smaller :=
                                    binarySmaller 8 functionTree argumentsTree
                                  rw [(syntaxDecodedCell_fields root _ depth inside).1]
                                  exact syntaxDepthCell_call_term root depth
                                    functionTree argumentsTree table inside
                                    (read argumentsTree.code (by
                                      change argumentsTree.code < bitNodeCode 8
                                        (bitNodeCode functionTree.code argumentsTree.code)
                                      exact smaller.2))
                          | succ tag =>
                              apply invalidCase
                              · left; change bitLeafCode (tag + 5) ≠ 0
                                unfold bitLeafCode; omega
                              · change bitLeafCode (tag + 5) ≠ 2
                                unfold bitLeafCode; omega
                              · left; change bitLeafCode (tag + 5) ≠ 4
                                unfold bitLeafCode; omega
                              · left; change bitLeafCode (tag + 5) ≠ 6
                                unfold bitLeafCode; omega
                              · left; change bitLeafCode (tag + 5) ≠ 8
                                unfold bitLeafCode; omega
                              · rfl
theorem syntaxDecodedCell_root (root : Nat) :
    syntaxFormula (syntaxDecodedCell root root 0) - 1 =
      substitutedCode root := by
  simp only [syntaxDecodedCell, Nat.zero_add, gt_iff_lt,
    lt_irrefl, ↓reduceIte, syntaxPack_formula]
  cases decoded : Formula.decode root with
  | none => simp [substitutedCode, decoded]
  | some formula =>
      simp [substitutedCode, decoded, Formula.instantiateDepth_zero]

theorem syntaxDepthOutput_correct_of_step
    (root : Nat)
    (stepSound : ∀ index table,
      (∀ previous, previous < index →
        table[previous]? = some (syntaxDecodedRow root previous)) →
      syntaxDepthRow root index table = syntaxDecodedRow root index) :
    syntaxDepthOutput root = substitutedCode root := by
  have row : (syntaxDepthTable root)[root]? =
      some (syntaxDecodedRow root root) := by
    exact uniformSyntaxTable_sound
      (fun input index table => syntaxDepthRow input index table)
      (fun input index => syntaxDecodedRow input index)
      root (root + 1)
      (fun index table previous => stepSound index table previous)
      root (by omega)
  simp only [syntaxDepthOutput, syntaxReadRow, row,
    Option.getD_some, syntaxDecodedRow,
    List.getElem?_map, List.getElem?_range,
    Nat.zero_lt_succ, Option.map_some,
    Option.getD_some, syntaxDecodedCell_root]

theorem syntaxDepthOutput_primrec : Primrec syntaxDepthOutput := by
  have read : Primrec (fun root : Nat =>
      syntaxReadRow (syntaxDepthTable root) root 0) :=
    (syntaxReadRow_primrec.comp
      (Primrec.pair syntaxDepthTable_primrec
        (Primrec.pair Primrec.id (Primrec.const 0)))).of_eq
          (fun _ => rfl)
  exact (Primrec.nat_sub.comp (syntaxFormula_primrec.comp read)
    (Primrec.const 1)).of_eq (fun _ => rfl)

theorem syntaxDepthOutput_code :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      ∀ number, function.eval [number] = syntaxDepthOutput number :=
  PRCode.from_primrec_unary syntaxDepthOutput_primrec

theorem substitutedCode_primrec_of_syntaxDepthCorrect
    (correct : ∀ number, syntaxDepthOutput number = substitutedCode number) :
    Primrec substitutedCode :=
  syntaxDepthOutput_primrec.of_eq correct

theorem fixedPoint_internal_of_syntaxDepthCorrect
    (correct : ∀ number, syntaxDepthOutput number = substitutedCode number)
    (body : Formula) (onlyParameter : body.OneParameter) :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      (Provable (.implies (fixedPoint function body)
        (body.instantiate
          (compactNumeral (fixedPoint function body).code))) ∧
       Provable (.implies
        (body.instantiate
          (compactNumeral (fixedPoint function body).code))
        (fixedPoint function body))) := by
  obtain ⟨function, wellFormed, unary, evaluates⟩ :=
    syntaxDepthOutput_code
  exact ⟨function, wellFormed, unary,
    fixedPoint_internal function wellFormed unary
      (fun number => (evaluates number).trans (correct number))
      body onlyParameter⟩

theorem syntaxPack_eta (entry : Nat) :
    syntaxPack (syntaxTerm entry) (syntaxArguments entry)
      (syntaxFormula entry) = entry := by
  change Kafes.Sayi.pair (Kafes.Sayi.left entry)
    (Kafes.Sayi.pair
      (Kafes.Sayi.left (Kafes.Sayi.right entry))
      (Kafes.Sayi.right (Kafes.Sayi.right entry))) = entry
  rw [sayi_pair_left_right (Kafes.Sayi.right entry),
    sayi_pair_left_right entry]

theorem syntaxDepthCell_arguments_sound (root number depth : Nat)
    (table : List (List Nat)) (inside : depth + number ≤ root)
    (previous : ∀ child, child < number →
      table[child]? = some (syntaxDecodedRow root child)) :
    syntaxArguments (syntaxDepthCell root number table depth) =
      syntaxArguments (syntaxDecodedCell root number depth) := by
  cases tree : Kafes.Sayi.treeOf number with
  | leaf value =>
      have coded : number = bitLeafCode value := by
        have same := tree_code_of number
        rw [tree] at same
        exact same.symm
      rw [coded]
      exact congrArg syntaxArguments (syntaxDepthCell_leaf root depth value table)
  | node first second =>
      have coded : number = (Kafes.Sayi.Tree.node first second).code := by
        have same := tree_code_of number
        rw [tree] at same
        exact same.symm
      subst number
      have children := bitNodeCode_children_lt first.code second.code
      have firstSmaller : first.code <
          (Kafes.Sayi.Tree.node first second).code := by
        change first.code < bitNodeCode first.code second.code
        exact children.1
      have secondSmaller : second.code <
          (Kafes.Sayi.Tree.node first second).code := by
        change second.code < bitNodeCode first.code second.code
        exact children.2
      have depthBound : depth ≤ root := by omega
      rw [(syntaxDecodedCell_fields root _ depth inside).2.1]
      exact syntaxDepthCell_node_arguments root depth first second table inside
        (syntaxReadRow_decoded root first.code depth table
          (previous first.code firstSmaller) depthBound)
        (syntaxReadRow_decoded root second.code depth table
          (previous second.code secondSmaller) depthBound)

theorem syntaxDepthCell_sound (root number depth : Nat)
    (table : List (List Nat))
    (previous : ∀ child, child < number →
      table[child]? = some (syntaxDecodedRow root child)) :
    syntaxDepthCell root number table depth =
      syntaxDecodedCell root number depth := by
  by_cases inside : depth + number ≤ root
  · have termField := syntaxDepthCell_term_sound root number depth
      table inside previous
    have argumentsField := syntaxDepthCell_arguments_sound root number depth
      table inside previous
    have formulaField := syntaxDepthCell_formula_sound root number depth
      table inside previous
    calc
      syntaxDepthCell root number table depth =
          syntaxPack (syntaxTerm (syntaxDepthCell root number table depth))
            (syntaxArguments (syntaxDepthCell root number table depth))
            (syntaxFormula (syntaxDepthCell root number table depth)) :=
        (syntaxPack_eta _).symm
      _ = syntaxPack (syntaxTerm (syntaxDecodedCell root number depth))
            (syntaxArguments (syntaxDecodedCell root number depth))
            (syntaxFormula (syntaxDecodedCell root number depth)) := by
        rw [termField, argumentsField, formulaField]
      _ = syntaxDecodedCell root number depth := syntaxPack_eta _
  · have outside : depth + number > root := by omega
    simp [syntaxDepthCell, syntaxDecodedCell, outside]

theorem syntaxDepthRow_sound (root number : Nat)
    (table : List (List Nat))
    (previous : ∀ child, child < number →
      table[child]? = some (syntaxDecodedRow root child)) :
    syntaxDepthRow root number table = syntaxDecodedRow root number := by
  have cells : syntaxDepthCell root number table =
      syntaxDecodedCell root number := by
    funext depth
    exact syntaxDepthCell_sound root number depth table previous
  exact congrArg
    (fun function : Nat → Nat => (List.range (root + 1)).map function) cells

theorem syntaxDepthOutput_correct (root : Nat) :
    syntaxDepthOutput root = substitutedCode root :=
  syntaxDepthOutput_correct_of_step root
    (fun index table previous =>
      syntaxDepthRow_sound root index table previous)

theorem substitutedCode_primrec : Primrec substitutedCode :=
  syntaxDepthOutput_primrec.of_eq syntaxDepthOutput_correct

theorem substitutedCode_code :
    ∃ function : PRCode, function.WellFormed ∧ function.arity = 1 ∧
      ∀ number, function.eval [number] = substitutedCode number :=
  PRCode.from_primrec_unary substitutedCode_primrec

#guard syntaxDepthOutput 0 == substitutedCode 0
#guard syntaxDepthOutput 1 == substitutedCode 1

#print axioms syntaxDepthCell_primrec
#print axioms syntaxDepthRow_primrec
#print axioms syntaxDepthTable_primrec
#print axioms syntaxDepthOutput_primrec
#print axioms syntaxDepthOutput_code
#print axioms fixedPoint_internal_of_syntaxDepthCorrect
#print axioms syntaxDepthRow_leaf
#print axioms syntaxDepthCell_node_arguments
#print axioms syntaxDepthCell_formula_sound
#print axioms syntaxDepthCell_bound_term
#print axioms syntaxDepthCell_successor_term
#print axioms syntaxDepthCell_add_term
#print axioms syntaxDepthCell_multiply_term
#print axioms prCodeArgs_decode_code_right
#print axioms syntaxDepthCell_call_term
#print axioms syntaxDepthCell_invalid_term
#print axioms syntaxDepthCell_term_sound
#print axioms syntaxDepthOutput_correct
#print axioms substitutedCode_primrec
#print axioms substitutedCode_code

end Kafes.Aritmetik
