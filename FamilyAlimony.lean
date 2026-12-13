import FamilyAlimony.Basic
import FamilyAlimony.Generated

open FamilyAlimony.Generated

/-
`lake build` elaborates every theorem.
These commands record the axioms of one theorem of each kind.
`tools/verify.py` prints the axioms of every theorem.
-/

#print axioms order_shares_ok
#print axioms withholding_ok
#print axioms order_share_count
#print axioms withholding_count
#print axioms FamilyAlimony.orderShare_monotone
#print axioms FamilyAlimony.two_children_are_not_half
