module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Rule.Grant
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Exiting behind another pin group
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open Ranked Wings
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {P : Palette N} {S : Scene P} {B : Badge P}
variable {m n : Machine P} {E F G : N}

namespace Machine

def swing (n : Machine P) (p c : Loom P n.A) :
    ((n.take p).take c).Iso ((n.take c).take p) :=
  .pins (pinSwap ..)

end Machine

open Machine

abbrev unfurl (n : Machine P) (c : Loom P n.A) (E : N) :
    IsoA ((n.take c).amb ⊗ₒ E) (n.amb ⊗ₒ E ⊗ₒ cash c) :=
  (hatch n c E).trans ((IsoA.refl _).tensor (tBraid ..))

lemma unfurl_apply (S : Scene P) (n : Machine P) (c : Loom P n.A) (E : N) :
    (unfurl n c E).hom.push ((S.rel (n.take c)).tensor ⊤) = sail (S.link n c) E := by
  unfold unfurl hatch
  simp only [IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom, IsoA.symm_hom]
  rw [Mor.seq_push,Mor.seq_push,Sb.push_tensor,Mor.aid_push]
  rfl

abbrev around (n : Machine P) (p c : Loom P n.A) (E : N) :=
  (((swing n p c).coh.symm).tensor (IsoA.refl E)).trans (unfurl (n.take p) c E)

lemma around_apply (hs : S.Sound) (n : Machine P) (p c : Loom P n.A) (E : N) :
    (around n p c E).hom.push ((S.rel ((n.take c).take p)).tensor ⊤) =
      sail (S.link (n.take p) c) E := by
  unfold around
  rw [IsoA.trans_hom,Mor.seq_push,IsoA.tensor_hom,Sb.push_tensor,
      IsoA.refl_hom,Mor.aid_push,← hs.iso (swing n p c),← Mor.seq_push,
      IsoA.symm_hom,IsoA.hom_inv,Mor.aid_push,unfurl_apply]

omit [Abel N] [Measured N] [TensorMeasured N] in
lemma around_comm (n : Machine P) (p c : Loom P n.A) (E : N) (f : Mor (cash p) F) :
    (around n p c E).hom ≫ₐ pay n p f (E ⊗ₒ cash c) =
    pay (n.take c) p f E ≫ₐ ((unfurl n c E).hom ▷ₐ F) := by
  unfold around swing pay unfurl hatch leanRight onTake pinSwap
  erw [Iso.pins_coh, Ctx.Iso.coh_trans, Ctx.Iso.coh_trans, Ctx.Iso.coh_pair, Ctx.Iso.coh_refl,
    Ctx.Iso.coh_braid, Ctx.Iso.coh_symm, Ctx.Iso.coh_assoc, Ctx.Iso.coh_assoc]
  strings!

lemma Meter.pay_swing {M : ModeAlg} (L : Meter M P) (hs : S.Sound) (p c : Loom P n.A)
    {U} (hu : U ≤ sail (S.link (n.take p) c) E) (u) :
    rk U ≤ rk ((pay n p (L.batch p u).map _).push U) +
      L.defect S (n.take c) p u * len N E := by
  rw [← around_apply hs, IsoA.push_eq_pull, ← Mor.push_le_iff] at hu
  refine le_trans (by exact (rk_iso (around n p c E).symm U).ge)
    ((L.pay_bound (n := n.take c) p u hu).trans ?_)
  rw [← rk_iso ((unfurl n c E).tensor (.refl _)),
    ← Mor.seq_push, ← Mor.seq_push, IsoA.tensor_hom, IsoA.refl_hom,
    ← around_comm,IsoA.inv_hom_seq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
