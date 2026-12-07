import Segre.SnevilySubsquare

/-! Main statements of the Lean part of Paper N and their axioms. Build: `lake exe cache get && lake build && lake env lean Check.lean`. -/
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
#print axioms hasTransversal_translate_iff
#print axioms hasTransversal_inv_iff
#print axioms quadrangle
#print axioms no_intercalate
#print axioms hasTransversal_card_three
#print axioms hasTransversal_of_small
#print axioms not_hasTransversal_E2
#print axioms hasTransversal_isotope_iff
#print axioms latin3
#print axioms prod_univ_eq_one_of_sq
