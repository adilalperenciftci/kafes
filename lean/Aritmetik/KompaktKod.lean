import Aritmetik.NumeralPR
import Aritmetik.Numeral

namespace Kafes.Aritmetik

def cantorTermNodeCode (first second : Nat) : Nat :=
  2 * cantorPair first second + 1

def cantorTermTaggedCode (tag body : Nat) : Nat :=
  cantorTermNodeCode (2 * tag) body

def cantorTermAddCode (first second : Nat) : Nat :=
  cantorTermTaggedCode 2 (cantorTermNodeCode first second)

def cantorTermMultiplyCode (first second : Nat) : Nat :=
  cantorTermTaggedCode 3 (cantorTermNodeCode first second)

theorem cantorTermAddCode_correct (first second : Term) :
    cantorTermAddCode first.cantorCode second.cantorCode =
      (Term.add first second).cantorCode := rfl

theorem cantorTermMultiplyCode_correct (first second : Term) :
    cantorTermMultiplyCode first.cantorCode second.cantorCode =
      (Term.multiply first second).cantorCode := rfl

theorem cantorTermNodeCode_primrec : Primrec₂ cantorTermNodeCode := by
  have doubled : Primrec₂ (fun first second : Nat =>
      2 * cantorPair first second) :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 2) cantorPair_primrec
  exact (Primrec.succ.comp₂ doubled).of_eq (fun _ _ => rfl)

theorem cantorTermTaggedCode_primrec : Primrec₂ cantorTermTaggedCode := by
  have doubleTag : Primrec₂ (fun tag (_ : Nat) => 2 * tag) :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 2) Primrec₂.left
  exact (cantorTermNodeCode_primrec.comp₂ doubleTag Primrec₂.right).of_eq
    (fun _ _ => rfl)

theorem cantorTermAddCode_primrec : Primrec₂ cantorTermAddCode := by
  have fixedTag : Primrec (fun body : Nat => cantorTermTaggedCode 2 body) :=
    cantorTermTaggedCode_primrec.comp (Primrec.const 2) Primrec.id
  exact (fixedTag.comp₂ cantorTermNodeCode_primrec).of_eq (fun _ _ => rfl)

theorem cantorTermMultiplyCode_primrec : Primrec₂ cantorTermMultiplyCode := by
  have fixedTag : Primrec (fun body : Nat => cantorTermTaggedCode 3 body) :=
    cantorTermTaggedCode_primrec.comp (Primrec.const 3) Primrec.id
  exact (fixedTag.comp₂ cantorTermNodeCode_primrec).of_eq (fun _ _ => rfl)

def cantorCompactValue (number : Nat) (table : List Nat) : Nat :=
  if number = 0 then 0
  else if number = 1 then cantorTermSuccessorCode 0
  else cantorTermAddCode
    (cantorTermMultiplyCode (numeral 2).cantorCode
      (table[number / 2]?.getD 0))
    (if number % 2 = 0 then 0 else cantorTermSuccessorCode 0)

def cantorCompactTable (limit : Nat) : List Nat :=
  limit.rec [] (fun number table => table ++ [cantorCompactValue number table])

def cantorCompactCode (number : Nat) : Nat :=
  (cantorCompactTable (number + 1))[number]?.getD 0


theorem cantorCompactTable_length (limit : Nat) :
    (cantorCompactTable limit).length = limit := by
  induction limit with
  | zero => rfl
  | succ limit hypothesis =>
      change (cantorCompactTable limit ++
        [cantorCompactValue limit (cantorCompactTable limit)]).length = limit + 1
      simp only [List.length_append, List.length_singleton, hypothesis]

theorem cantorCompactValue_sound (table : List Nat) (number : Nat)
    (previous : ∀ index, index < number →
      table[index]?.getD 0 = (compactNumeral index).cantorCode) :
    cantorCompactValue number table = (compactNumeral number).cantorCode := by
  by_cases zero : number = 0
  · subst number
    have compactZero : compactNumeral 0 = Term.zero := by
      rw [compactNumeral]
      simp only [↓reduceIte]
    rw [compactZero]
    change 0 = (Term.zero).cantorCode
    rfl
  by_cases one : number = 1
  · subst number
    have compactOne : compactNumeral 1 = Term.successor Term.zero := by
      rw [compactNumeral]
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    rw [compactOne]
    change cantorTermSuccessorCode 0 =
      (Term.successor Term.zero).cantorCode
    rfl
  have half : number / 2 < number := by omega
  have calculated := previous (number / 2) half
  rw [cantorCompactValue, ite_eq_right zero, ite_eq_right one, calculated]
  conv_rhs => rw [compactNumeral]
  simp only [ite_eq_right zero, ite_eq_right one]
  by_cases even : number % 2 = 0 <;> simp only [even, ↓reduceIte]
  all_goals rfl

theorem cantorCompactTable_sound (limit : Nat) :
    ∀ number, number < limit →
      (cantorCompactTable limit)[number]?.getD 0 =
        (compactNumeral number).cantorCode := by
  induction limit with
  | zero =>
      intro number smaller
      omega
  | succ limit hypothesis =>
      intro number smaller
      by_cases old : number < limit
      · change (cantorCompactTable limit ++
          [cantorCompactValue limit (cantorCompactTable limit)])[number]?.getD 0 =
            (compactNumeral number).cantorCode
        rw [List.getElem?_append_left
          (by simpa only [cantorCompactTable_length] using old)]
        exact hypothesis number old
      · have same : number = limit := by omega
        subst number
        have hit : (cantorCompactTable (limit + 1))[limit]? =
            some (cantorCompactValue limit (cantorCompactTable limit)) := by
          change (cantorCompactTable limit ++
            [cantorCompactValue limit (cantorCompactTable limit)])[limit]? = _
          simpa only [cantorCompactTable_length] using
            (List.getElem?_concat_length
              (l := cantorCompactTable limit)
              (a := cantorCompactValue limit (cantorCompactTable limit)))
        rw [hit]
        simpa only [Option.getD_some] using
          cantorCompactValue_sound (cantorCompactTable limit) limit hypothesis

theorem cantorCompactCode_correct (number : Nat) :
    cantorCompactCode number = (compactNumeral number).cantorCode :=
  cantorCompactTable_sound (number + 1) number (by omega)

theorem cantorCompactValue_primrec :
    Primrec₂ (fun (number : Nat) (table : List Nat) =>
      cantorCompactValue number table) := by
  have half : Primrec (fun input : Nat × List Nat => input.1 / 2) :=
    Primrec.nat_div.comp Primrec.fst (Primrec.const 2)
  have earlier : Primrec (fun input : Nat × List Nat =>
      input.2[input.1 / 2]?.getD 0) :=
    Primrec.option_getD_default.comp
      (Primrec.list_getElem?.comp Primrec.snd half)
  have even : PrimrecPred (fun input : Nat × List Nat =>
      input.1 % 2 = 0) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
      (Primrec.const 0)
  have bit : Primrec (fun input : Nat × List Nat =>
      if input.1 % 2 = 0 then 0 else cantorTermSuccessorCode 0) :=
    Primrec.ite even (Primrec.const 0)
      (Primrec.const (cantorTermSuccessorCode 0))
  have multiplied : Primrec (fun input : Nat × List Nat =>
      cantorTermMultiplyCode (numeral 2).cantorCode
        (input.2[input.1 / 2]?.getD 0)) :=
    cantorTermMultiplyCode_primrec.comp
      (Primrec.const (numeral 2).cantorCode) earlier
  have combined : Primrec (fun input : Nat × List Nat =>
      cantorTermAddCode
        (cantorTermMultiplyCode (numeral 2).cantorCode
          (input.2[input.1 / 2]?.getD 0))
        (if input.1 % 2 = 0 then 0 else cantorTermSuccessorCode 0)) :=
    cantorTermAddCode_primrec.comp multiplied bit
  have zero : PrimrecPred (fun input : Nat × List Nat => input.1 = 0) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 0)
  have one : PrimrecPred (fun input : Nat × List Nat => input.1 = 1) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 1)
  exact ((Primrec.ite zero (Primrec.const 0)
    (Primrec.ite one (Primrec.const (cantorTermSuccessorCode 0))
      combined)).of_eq (fun _ => rfl)).to₂

theorem cantorCompactTable_primrec : Primrec cantorCompactTable := by
  have step : Primrec₂ (fun (number : Nat) (table : List Nat) =>
      table ++ [cantorCompactValue number table]) :=
    Primrec.list_concat.comp₂ Primrec₂.right cantorCompactValue_primrec
  exact (Primrec.nat_rec₁ ([] : List Nat) step).of_eq (fun _ => rfl)

theorem cantorCompactCode_primrec : Primrec cantorCompactCode := by
  have table : Primrec (fun number : Nat =>
      cantorCompactTable (number + 1)) :=
    cantorCompactTable_primrec.comp (Primrec.succ.comp Primrec.id)
  exact (Primrec.option_getD_default.comp
    (Primrec.list_getElem?.comp table Primrec.id)).of_eq (fun _ => rfl)

theorem cantorCompactNumeral_primrec :
    Primrec (fun number : Nat => (compactNumeral number).cantorCode) :=
  cantorCompactCode_primrec.of_eq cantorCompactCode_correct

#print axioms cantorCompactCode_correct
#print axioms cantorCompactNumeral_primrec

end Kafes.Aritmetik
