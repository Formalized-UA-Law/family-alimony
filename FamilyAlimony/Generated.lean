import FamilyAlimony.Basic

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace FamilyAlimony.Generated

open FamilyAlimony

/- Corpus commit `736055ecb1cecf8a1a739a04ae59545ebcbd44fd`. -/

def orderShares : List OrderShare := [
  { code := 1830000, headingOrdinal := 1, part := 5, index := 1, line := 3104, children := 1, atLeast := false, share := { num := 1, den := 4 }, excluded := false },
  { code := 1830000, headingOrdinal := 1, part := 5, index := 2, line := 3104, children := 2, atLeast := false, share := { num := 1, den := 3 }, excluded := false },
  { code := 1830000, headingOrdinal := 1, part := 5, index := 3, line := 3104, children := 3, atLeast := true, share := { num := 1, den := 2 }, excluded := false },
]

def withholdingShares : List Withholding := [
  { code := 1870000, headingOrdinal := 1, part := 3, index := 1, line := 3167, share := { num := 1, den := 2 }, excluded := false },
]

theorem order_shares_ok : orderSharesOk orderShares = true := by decide
theorem withholding_ok : withholdingOk withholdingShares = true := by decide

theorem order_share_count : orderShares.length = 3 := rfl
theorem withholding_count : withholdingShares.length = 1 := rfl

/-- Line 3104: the order is capped at so many subsistence minimums per child. -/
def capMinimums : Nat := 10

/-- Line 3068: the guaranteed minimum per child, in percent of the subsistence minimum. -/
def floorPercent : Nat := 50

/-- Line 3122: the order in a fixed sum, in percent of the subsistence minimum. -/
def fixedOrderPercent : Nat := 50

theorem fixed_order_is_the_floor : fixedOrderPercent = floorPercent := rfl

/-- For every number of children and every subsistence minimum the floor is not above the cap. -/
theorem floor_is_not_above_cap (n M : Nat) :
    floorTimes100 floorPercent n M ≤ capTimes100 capMinimums n M := by
  show 50 * (n * M) ≤ 100 * 10 * (n * M)
  omega

/-- One child: the floor is above a quarter of earnings exactly below this many minimums. -/
theorem floor_above_order_one (E M : Nat) :
    FloorAboveOrder floorPercent 1 E M ↔ E < 2 * M := by
  show 100 * (1 * E) < 50 * (1 * M) * 4 ↔ _
  omega

theorem floor_above_order_two (E M : Nat) :
    FloorAboveOrder floorPercent 2 E M ↔ E < 3 * M := by
  show 100 * (1 * E) < 50 * (2 * M) * 3 ↔ _
  omega

/-- From three children on the share stays one half while the floor grows with every child. -/
theorem floor_above_order_from_three (n E M : Nat) (h : 3 ≤ n) :
    FloorAboveOrder floorPercent n E M ↔ E < (n * M) := by
  unfold FloorAboveOrder
  rw [orderShare_from_three n h]
  show 100 * (1 * E) < 50 * (n * M) * 2 ↔ _
  omega

/-- For every earnings and every positive subsistence minimum: with more children
than the earnings have units, the floor is above the half the order may take. -/
theorem floor_passes_the_order_share (n E M : Nat) (h : 3 ≤ n) (hM : 0 < M) (hE : E < n) :
    FloorAboveOrder floorPercent n E M :=
  (floor_above_order_from_three n E M h).mpr
    (Nat.lt_of_lt_of_le hE (Nat.le_mul_of_pos_right n hM))

/-- With twice as many, the floor is above the whole earnings. -/
theorem floor_passes_all_earnings (n E M : Nat) (hM : 0 < M) (hE : 2 * E < n) :
    100 * E < floorTimes100 floorPercent n M := by
  have := Nat.le_mul_of_pos_right n hM
  show 100 * E < 50 * (n * M)
  omega

/-- Where the cap, not the share, sets the order. -/
theorem cap_below_order_one (E M : Nat) :
    CapBelowOrder capMinimums 1 E M ↔ 40 * M < E := by
  show 10 * (1 * M) * 4 < 1 * E ↔ _
  omega

theorem cap_below_order_two (E M : Nat) :
    CapBelowOrder capMinimums 2 E M ↔ 60 * M < E := by
  show 10 * (2 * M) * 3 < 1 * E ↔ _
  omega

theorem cap_below_order_from_three (n E M : Nat) (h : 3 ≤ n) :
    CapBelowOrder capMinimums n E M ↔ 20 * (n * M) < E := by
  unfold CapBelowOrder
  rw [orderShare_from_three n h]
  show 10 * (n * M) * 2 < 1 * E ↔ _
  omega

end FamilyAlimony.Generated
