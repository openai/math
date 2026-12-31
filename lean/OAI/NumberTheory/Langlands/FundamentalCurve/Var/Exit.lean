module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Rank
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank

/-!
# State exit

Pay the indicated pins of an enlarged state through their meter checks.
On the section cut tensor any coefficient the kernel rank is exactly
the meter defect times the coefficient length. The rank bound for any
structured rule on the enlarged state crucially only pays at the
**code** length. At critical exits (zero defect and exact price ratio)
this gives monotonicity of weight.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N]
variable {P : Palette N}
variable {m n d : Machine P} {A : Shape}
variable {E F G : N}

def pay (n : Machine P) (c : Loom P n.A) (f : Mor (cash c) F) (E : N) :
    Mor ((n.take c).amb ⊗ₒ E) ((n.amb ⊗ₒ E) ⊗ₒ F) :=
  (leanRight (n.onTake c)).inv ≫ₐ _ ◁ₐ f

variable [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {S : Scene P}

theorem pay_tote (n : Machine P) (c : Loom P n.A) (f : Mor (cash c) F)
    (U : Sb (n.amb ⊗ₒ E)) (V : Sb (cash c)) :
    (pay n c f E).push (tote (n.onTake c) V U) = U.tensor (f.push V) := by
  unfold pay tote
  rw [← Mor.seq_push, IsoA.hom_inv_seq, Sb.push_tensor, Mor.aid_push]

theorem pay_rk_full (S : Scene P) (n : Machine P) (c : Loom P n.A)
    (f : Mor (cash c) F) (E : N) :
    rk ((pay n c f E).push ((S.rel (n.take c)).tensor ⊤)) =
    rk ((n.amb ◁ₐ f).push (S.link n c)) * len N E := by
  let e : IsoA ((n.amb ⊗ₒ E) ⊗ₒ F) ((n.amb ⊗ₒ F) ⊗ₒ E) := leanRight (.refl _)
  rw [← rk_iso e, ← Mor.seq_push]
  have h : pay n c f E ≫ₐ e.hom =
      ((n.onTake c).inv ≫ₐ n.amb ◁ₐ f) ▷ₐ E := by
    unfold pay e leanRight
    strings!
  rw [h, Sb.push_tensor, Mor.aid_push, Mor.seq_push, Sb.rk_tensor, Sb.rk_top]
  rfl

namespace Meter
open Ranked
variable (L : Meter M P)

theorem pay_kernel (S : Scene P) (n : Machine P) (c : Loom P n.A) (u) (E : N) :
    rk ((S.rel (n.take c)).tensor ⊤ ⊓ (pay n c (L.batch c u).map E).pull ⊥) =
    L.defect S n c u * len N E := by
  apply add_left_cancel (a := rk ((pay n c (L.batch c u).map E).push
    ((S.rel (n.take c)).tensor ⊤)))
  rw [← rk_drop, pay_rk_full, Sb.rk_tensor, Sb.rk_top, ← add_mul, Meter.defect,
    ← rk_drop, Scene.rk_link]
  rfl

theorem pay_bound (c : Loom P n.A) (u)
    {U : Sb ((n.take c).amb ⊗ₒ E)} (h : U ≤ (S.rel (n.take c)).tensor ⊤) :
    rk U ≤ rk ((pay n c (L.batch c u).map E).push U) +
      L.defect S n c u * len N E :=
  (rk_drop (pay n c (L.batch c u).map E) U).le.trans
    (add_le_add le_rfl (le_trans (rk_mono (inf_le_inf h le_rfl))
      (pay_kernel L S n c u E).le))

end Meter

namespace Rule.Structural

open Ranked

variable {T : Rule m E}

theorem pay_le (ht : Structural S T) (i : m.Emb n) (c : Loom P n.A) (f : Mor (cash c) F) :
    (pay n c f E).push (T _ (i.trans (.take _ c))) ≤ (T n i).tensor ⊤ := by
  refine le_trans (Mor.push_mono _ (ht.take i c)) ?_
  rw [pay_tote]
  exact Sb.tensor_mono le_rfl le_top

variable (L : Meter M P)

theorem rk_take_le (ht : Structural S T) (i : m.Emb n) (c : Loom P n.A) (u) :
    rk (T _ (i.trans (.take _ c))) ≤
      rk (T n i) * len N (L.batch c u).code +
      L.defect S n c u * len N E := by
  rw [← Sb.rk_top (L.batch c u).code, ← Sb.rk_tensor]
  exact (L.pay_bound c u (ht.le ..)).trans (add_le_add (rk_mono (ht.pay_le ..)) le_rfl)

theorem weight_take_of_critical (ht : Structural S T) (i : m.Emb n) (c : Loom P n.A) (u)
    (z : L.defect S n c u = 0)
    (h : S.total (n.take c) = S.total n * len N (L.batch c u).code) :
    weight S T (i.trans (.take _ c)) ≤ weight S T i := by
  rcases (len N).nonneg (L.batch c u).code |>.eq_or_lt with e|e
  · rw [weight, h, ← e, mul_zero, div_zero]
    exact weight_nonneg ..
  unfold weight
  rw [h, ← mul_div_mul_right (rk (T n i)) _ e.ne']
  have h' := ht.rk_take_le L i c u
  rw [z, zero_mul, add_zero] at h'
  exact div_le_div_of_nonneg_right h' (mul_nonneg (S.total_nonneg _) e.le)

end Rule.Structural
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

