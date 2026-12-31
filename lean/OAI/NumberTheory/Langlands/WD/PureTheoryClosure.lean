module

public import OAI.NumberTheory.Langlands.WD.PureTheory
import OAI.NumberTheory.Langlands.WD.PureExtensions

/-!
# Closure of PureTheory
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

theorem pureTheory : PureTheory where
  split := PureStructure.split
  iso_iff_coinv := PureStructure.iso_iff_coinv
  iso_iff_r := PureStructure.iso_iff_r
  subsingleton_hom := PureStructure.subsingleton_hom
  fss_iso_prod := PureStructure.fss_iso_prod
  pureFor_extension := PureStructure.pureFor_extension
  existsUnique_section := PureStructure.existsUnique_section
  fss_iso_pi := PureStructure.fss_iso_pi

end OAI.NumberTheory.Langlands.WD
