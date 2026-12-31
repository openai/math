module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS
public import OAI.NumberTheory.Langlands.Score.PiScore
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.Finset.Direct
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Sector wheel and steering scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {Z : Reg R} {ι : Type} [Fintype ι] [Nonempty ι]

/-- Equal-mass selector. -/
structure Wheel (ι : Type) [Fintype ι] (Z : Reg R) where
  spoke : ι → Z.Cut
  mass i : rk (spoke i) = Z.b.rank / Fintype.card ι
  full : Finset.univ.sup spoke = ⊤

namespace Wheel

open Combinatorics.Langlands Langlands

variable [NeutralTensor R] (w : Wheel ι Z)

def spin (X : ι → A.Cut) : (Z ⊗ᵣ A).Cut :=
  Finset.univ.sup fun i => (w.spoke i).tensor (X i)

omit [Coherent R] [Nonempty ι] in
lemma spin_const (X : A.Cut) :
    w.spin (fun _ => X) = (⊤ : Z.Cut).tensor X := by
  let f : SupBotHom Z.Cut (Z ⊗ᵣ A).Cut :=
    ⟨⟨(·.tensor X), fun _ _ => Sb.sup_tensor ..⟩, Sb.bot_tensor _ X⟩
  exact (map_finset_sup f ..).symm.trans (congrArg f w.full)

omit [Coherent R] [Nonempty ι] in
lemma spin_top : w.spin (fun _ => (⊤ : A.Cut)) = ⊤ := by
  rw [spin_const, Sb.top_tensor_top]

omit [Coherent R] [Nonempty ι] in
lemma spin_sup (X Y : ι → A.Cut) :
    w.spin (fun i => X i ⊔ Y i) = w.spin X ⊔ w.spin Y := by
  apply eq_of_forall_ge_iff
  intro c
  simp [spin, Sb.tensor_sup, forall_and]

lemma independent (A : Reg R) : Finset.univ.SupIndep fun i =>
    (w.spoke i).tensor (⊤ : A.Cut) := by
  apply Finset.supIndep_of_sum_le_rk_sup rk_bot
  change _ ≤ rk (w.spin _)
  simp only [spin_top, Sb.rk_tensor, w.mass, Reg.rk_top, Reg.rank_tensor,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

lemma spin_rank (X : ι → A.Cut) :
    rk (w.spin X) = (Z.b.rank / Fintype.card ι) * ∑ i, rk (X i) := by
  rw [spin, ((w.independent A).mono _).rk_sup rk_bot]
  · simp only [Sb.rk_tensor, w.mass, Finset.mul_sum]
  · exact fun _ _ => Sb.tensor_mono le_rfl le_top

lemma spin_inf (X Y : ι → A.Cut) :
    w.spin (fun i => X i ⊓ Y i) = w.spin X ⊓ w.spin Y := by
  rw [spin, spin, spin, (w.independent A).inf_sup_sup]
  · simp only [← Sb.rect_eq_tensor, IndepPair.rect_inf_rect, inf_idem]
  all_goals exact fun _ _ => Sb.tensor_mono le_rfl le_top

omit [Coherent R] [Nonempty ι] in
lemma spin_bot : w.spin (fun _ => (⊥ : A.Cut)) = ⊥ := by
  rw [spin_const, Sb.tensor_bot]

def steering (A : Reg R) : RankHom (ι → A.Cut) (Z ⊗ᵣ A).Cut where
  toFun := w.spin
  map_sup' := w.spin_sup
  map_inf' := w.spin_inf
  map_bot' := w.spin_bot
  map_top' := w.spin_top
  scale := Z.b.rank / Fintype.card ι
  scale_nonneg := div_nonneg Z.pos.le (by positivity)
  rk_apply' X := (w.spin_rank X).trans (by rw [rk_pi])

omit [NeutralTensor R] in
lemma pi_bd (F : ι → BS A) :
    (Score.pi fun i => (F i).s).Bounded := by
  choose a b h using fun i => (F i).bd
  refine ⟨Finset.univ.inf' Finset.univ_nonempty a,
    Finset.univ.sup' Finset.univ_nonempty b, Score.inRange_pi _ |>.mpr (fun i => ?_)⟩
  exact (h i).mono (Finset.inf'_le _ (Finset.mem_univ _))
    (Finset.le_sup' _ (Finset.mem_univ _))

def steer (F : ι → BS A) : BS (Z ⊗ᵣ A) :=
  ⟨(w.steering A).mapScore (Score.pi fun i => (F i).s), (pi_bd F).mapScore _⟩

lemma ge_steer (F : ι → BS A) (t : ℝ) :
    (w.steer F).s.ge t = w.spin (fun i => (F i).s.ge t) := rfl

/-- Spokes remain disjoint after specialization. -/
def Vibrant (v : R.Place) (T : ℝ) : Prop :=
  Finset.univ.sup (fun i => sp v T Z.b (w.spoke i)) = ⊤

def cost (v : R.Place) (T : ℝ) (F : ι → BS A) := (w.steer F).tax v T

end Wheel
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
