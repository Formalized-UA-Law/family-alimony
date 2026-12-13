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

end FamilyAlimony.Generated
