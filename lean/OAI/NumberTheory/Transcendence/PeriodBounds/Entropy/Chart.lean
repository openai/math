module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Alphabet
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Chart

public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

export OAI.NumberTheory.Transcendence.Schanuel (zipChart zipChart_apply zipChart_symm_apply allQ allK
  allQ_apply allK_apply allQ_symm_apply allK_symm_apply diffChart
  diffChart_apply diffChart_symm_apply Triangular GoodChart exists_goodChart_of_exact
  mixQuot mixQuot_apply mixQuot_symm_apply)

namespace GoodChart
export OAI.NumberTheory.Transcendence.Schanuel.GoodChart (mk zero add translate proj proj_apply proj_symm surjective
  add_symm split symm_zero incl incl_apply apply_incl injective exact sub of_addEquiv
  refl allQ allK diff zip triangular)
end GoodChart

end OAI.NumberTheory.Transcendence.PeriodBounds
