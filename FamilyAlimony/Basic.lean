/-
Shares of earnings already written in the Family Code for child maintenance.

`orderShare n` is the court-order share in article 183, part 5: one quarter
for one child, one third for two, and one half for every count of three or
more. Zero children are not a share. A subsistence minimum is not an
earnings share, so the cap of ten minimums stays outside this fraction.
The half in article 187 is a withholding threshold, not that schedule.
-/
namespace FamilyAlimony

structure Frac where
  num : Nat
  den : Nat
deriving Repr, DecidableEq, BEq, Inhabited

def Frac.wf (f : Frac) : Bool :=
  decide (0 < f.num) && decide (0 < f.den) && decide (Nat.gcd f.num f.den = 1)

def Frac.le (a b : Frac) : Bool :=
  decide (a.num * b.den ≤ b.num * a.den)

def Frac.eq (a b : Frac) : Bool :=
  decide (a.num = b.num) && decide (a.den = b.den)

/-- Court-order share of earnings for `n` children. `n = 0` is not a share. -/
def orderShare (n : Nat) : Frac :=
  if n = 0 then { num := 0, den := 1 }
  else if n = 1 then { num := 1, den := 4 }
  else if n = 2 then { num := 1, den := 3 }
  else { num := 1, den := 2 }

structure OrderShare where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  children : Nat
  /-- `true` means this record is the text's «трьох і більше». -/
  atLeast : Bool
  share : Frac
  excluded : Bool
deriving Repr, DecidableEq, BEq

structure Withholding where
  code : Nat
  headingOrdinal : Nat
  part : Nat
  index : Nat
  line : Nat
  share : Frac
  excluded : Bool
deriving Repr, DecidableEq, BEq

def orderSharesOk (xs : List OrderShare) : Bool :=
  xs.all fun item =>
    Frac.wf item.share &&
      decide (0 < item.code) &&
      decide (0 < item.headingOrdinal) &&
      decide (0 < item.part) &&
      decide (0 < item.index) &&
      decide (0 < item.line) &&
      decide (0 < item.children) &&
      Frac.eq item.share (orderShare item.children) &&
      (item.atLeast == decide (3 ≤ item.children))

def withholdingOk (xs : List Withholding) : Bool :=
  xs.all fun item =>
    Frac.wf item.share &&
      decide (0 < item.code) &&
      decide (0 < item.headingOrdinal) &&
      decide (0 < item.part) &&
      decide (0 < item.index) &&
      decide (0 < item.line) &&
      Frac.eq item.share { num := 1, den := 2 }

theorem orderShare_one : orderShare 1 = { num := 1, den := 4 } := by rfl

theorem orderShare_two : orderShare 2 = { num := 1, den := 3 } := by rfl

theorem orderShare_zero_is_not_a_share : Frac.wf (orderShare 0) = false := by decide

theorem orderShare_from_three (n : Nat) (h : 3 ≤ n) :
    orderShare n = { num := 1, den := 2 } := by
  cases n with
  | zero => exact absurd h (by decide)
  | succ n1 =>
    cases n1 with
    | zero => exact absurd h (by decide)
    | succ n2 =>
      cases n2 with
      | zero => exact absurd h (by decide)
      | succ _ => rfl

/-- Adding a child never lowers the court-order share. From three onward it stays one half. -/
theorem orderShare_monotone (n : Nat) (h : 1 ≤ n) :
    Frac.le (orderShare n) (orderShare (n + 1)) = true := by
  cases n with
  | zero => exact absurd h (by decide)
  | succ n1 =>
    cases n1 with
    | zero => rfl
    | succ n2 =>
      cases n2 with
      | zero => rfl
      | succ _ => rfl

theorem orderShare_at_most_half (n : Nat) (h : 1 ≤ n) :
    Frac.le (orderShare n) { num := 1, den := 2 } = true := by
  cases n with
  | zero => exact absurd h (by decide)
  | succ n1 =>
    cases n1 with
    | zero => decide
    | succ n2 =>
      cases n2 with
      | zero => decide
      | succ _ => rfl

/-- Two children are one third, not the half that two separate quarters would make. -/
theorem two_children_are_not_half :
    Frac.eq (orderShare 2) { num := 1, den := 2 } = false := by decide

theorem two_quarters_match_one_half :
    Frac.le { num := 2, den := 4 } { num := 1, den := 2 } = true ∧
      Frac.le { num := 1, den := 2 } { num := 2, den := 4 } = true := by
  decide

theorem Frac.le_refl (a : Frac) : Frac.le a a = true := by
  unfold Frac.le
  exact decide_eq_true (Nat.le_refl (a.num * a.den))

theorem Frac.eq_false_of_num_ne (a b : Frac) (h : a.num ≠ b.num) :
    Frac.eq a b = false := by
  unfold Frac.eq
  rw [decide_eq_false h]
  rfl

end FamilyAlimony
