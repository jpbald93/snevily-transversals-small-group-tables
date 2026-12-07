import Snevily.SnevilySubsquare
import Snevily.General
import Snevily.K4

/-! Main statements of the Lean part and their axioms. Build: `lake exe cache get && lake build && lake env lean Check.lean`. -/
open SnevilySub
#check @hasTransversal_isotope_iff
#check @hasTransversal_translate_iff
#check @hasTransversal_inv_iff
#check @quadrangle
#check @no_intercalate
#check @latin3
#check @hasTransversal_card_three
#check @hasTransversal_card_two
#check @hasTransversal_univ
#check @hasTransversal_erase
#check @hasTransversal_of_small
#check @prod_univ_eq_one_of_sq
#check @not_hasTransversal_E2
#check @hasTransversal_map_iff
#check @not_hasTransversal_E2_general
#check @quadrat_mul
#check @k4_of_residue
#check @hasTransversal_card_four_of_residue
#check @Residue
#print axioms hasTransversal_translate_iff
#print axioms hasTransversal_inv_iff
#print axioms quadrangle
#print axioms no_intercalate
#print axioms hasTransversal_card_three
#print axioms hasTransversal_of_small
#print axioms not_hasTransversal_E2
#print axioms hasTransversal_map_iff
#print axioms not_hasTransversal_E2_general
#print axioms quadrat_mul
#print axioms k4_of_residue
#print axioms hasTransversal_card_four_of_residue
#print axioms hasTransversal_isotope_iff
#print axioms latin3
#print axioms prod_univ_eq_one_of_sq
