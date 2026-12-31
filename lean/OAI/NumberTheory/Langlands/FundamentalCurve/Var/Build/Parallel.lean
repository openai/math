module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Codim


/-!
# Square pullbacks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]
  {X Y U V : C}
  (f : Mor X U) (g : Mor Y V) (s : Sb U) (t : Sb V)

lemma pre_box :
    (f ⊗ₐ g).pull (s.boxPlus t) = (f.pull s).boxPlus (g.pull t) := by
  rw [← s.ker_proj, ← t.ker_proj, ← ker_pair, ← Mor.ker_seq,
    ← tMap_seq,ker_pair,Mor.ker_seq,Mor.ker_seq]

lemma pre_right :
    (f ⊗ₐ g).pull ((tRight V).sub s) = (f.pull s).boxPlus g.ker := by
  rw [← Sb.boxPlus_bot, pre_box,Mor.pull_bot]

variable {f g}

lemma pre_tensor (h : f.Monic) (l : g.Monic) :
    (f ⊗ₐ g).pull (s.tensor t) = (f.pull s).tensor (g.pull t) := by
  rw [Sb.tensor_eq_inf,Mor.pull_inf,pre_right,← Sb.bot_boxPlus, pre_box,
    Mor.pull_bot,l.ker,h.ker,Sb.boxPlus_bot,Sb.bot_boxPlus,Sb.tensor_eq_inf]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
