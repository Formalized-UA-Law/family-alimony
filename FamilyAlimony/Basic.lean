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

/-
Sums. `E` is the payer's earnings and `M` the subsistence minimum for a child of
the given age, both in one unit of money and for one period. All children are
taken to be of one age group, so one `M` serves them all. Nothing is divided:
each comparison is multiplied through.
-/

/-- The floor for `n` children at `p` percent of the minimum each, times 100. -/
def floorTimes100 (p n M : Nat) : Nat := p * (n * M)

/-- The cap for `n` children at `k` minimums each, times 100. -/
def capTimes100 (k n M : Nat) : Nat := 100 * k * (n * M)

/-- The floor for `n` children is above the order share of earnings `E`. -/
def FloorAboveOrder (p n E M : Nat) : Prop :=
  100 * ((orderShare n).num * E) < floorTimes100 p n M * (orderShare n).den

/-- The cap for `n` children is below the order share of earnings `E`. -/
def CapBelowOrder (k n E M : Nat) : Prop :=
  k * (n * M) * (orderShare n).den < (orderShare n).num * E

/-- For every positive number of children: one more child never raises what the
order share gives per child. -/
theorem per_child_share_does_not_grow (n : Nat) (h : 1 ≤ n) :
    (orderShare (n + 1)).num * ((orderShare n).den * n) ≤
      (orderShare n).num * ((orderShare (n + 1)).den * (n + 1)) :=
  match n, h with
  | 1, _ => by decide
  | 2, _ => by decide
  | k + 3, _ => by
    show 1 * (2 * (k + 3)) ≤ 1 * (2 * (k + 3 + 1))
    omega

/-- Each of two children and each of three gets one sixth; an only child gets a quarter. -/
theorem two_and_three_children_get_the_same_each :
    (orderShare 2).num * ((orderShare 3).den * 3) = (orderShare 3).num * ((orderShare 2).den * 2) := by
  decide

/-
Part three of article 183: when the eldest child comes of age, the share goes on
«за вирахуванням тієї рівної частки, що припадала на дитину». The text writes no
number here. Read as arithmetic, `n` children at a share `s` leave `s * (n - 1) / n`.
The schedule of the order for `n - 1` children is a second answer to the same
question. Whether part three applies to a share set by an order is for a lawyer.
-/

/-- What is left after one equal share is taken off equals the order share for one child fewer. -/
def RemainderMatchesOrder (n : Nat) : Prop :=
  (orderShare n).num * (n - 1) * (orderShare (n - 1)).den =
    (orderShare (n - 1)).num * ((orderShare n).den * n)

/-- For every number of children from two: the two answers agree only for three children. -/
theorem remainder_matches_order_only_at_three (n : Nat) (h : 2 ≤ n) :
    RemainderMatchesOrder n ↔ n = 3 :=
  match n, h with
  | 2, _ => by unfold RemainderMatchesOrder; decide
  | 3, _ => by unfold RemainderMatchesOrder; decide
  | 4, _ => by unfold RemainderMatchesOrder; decide
  | k + 5, _ => by
    show 1 * (k + 5 - 1) * 2 = 1 * (2 * (k + 5)) ↔ k + 5 = 3
    omega

/-- For every number of children from two: the remainder is never above the order share. -/
theorem remainder_is_at_most_order (n : Nat) (h : 2 ≤ n) :
    (orderShare n).num * (n - 1) * (orderShare (n - 1)).den ≤
      (orderShare (n - 1)).num * ((orderShare n).den * n) :=
  match n, h with
  | 2, _ => by decide
  | 3, _ => by decide
  | 4, _ => by decide
  | k + 5, _ => by
    show 1 * (k + 5 - 1) * 2 ≤ 1 * (2 * (k + 5))
    omega

/-
Article 196. `D` is one overdue sum and `d` the days it has been overdue. The
penalty is `r` percent a day and at most `c` percent of the debt; the value is
kept times 100. A debt that grows by a new payment each month is several such
sums, each with its own days; that sum is not modelled here.
-/

/-- The penalty on debt `D` after `d` days, times 100. -/
def penaltyTimes100 (r c D d : Nat) : Nat := min (r * (D * d)) (c * D)

theorem Frac.le_refl (a : Frac) : Frac.le a a = true := by
  unfold Frac.le
  exact decide_eq_true (Nat.le_refl (a.num * a.den))

theorem Frac.eq_false_of_num_ne (a b : Frac) (h : a.num ≠ b.num) :
    Frac.eq a b = false := by
  unfold Frac.eq
  rw [decide_eq_false h]
  rfl

end FamilyAlimony
