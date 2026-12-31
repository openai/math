module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ExactJoin
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.Finset.Direct

/-!
# Specialization split into sectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {Z : Reg R} {ι : Type} [Fintype ι] [Nonempty ι]
variable [NeutralTensor R] {v : R.Place} {T : ℝ} [v.canSpec.Good]

namespace Wheel.Vibrant

open Langlands

variable {w : Wheel ι Z} (h : w.Vibrant v T)
include h

omit [Coherent R] [Nonempty ι] in
lemma full (A : Reg R) :
    Finset.univ.sup (fun i =>
      sp v T (Z ⊗ᵣ A).b ((w.spoke i).tensor ⊤)) = ⊤ := by
  change Finset.univ.sup (fun i => v.canSpec.sp _ _ (Z.b.tensor A.b)
    ((w.spoke i).tensor ⊤)) = ⊤
  simp only [Specialization.sp_lft]
  let f : SupBotHom _ _ := ⟨⟨v.lft (-T) 0 Z.b A.b, fun _ _ => v.lft_sup ..⟩, v.lft_bot ..⟩
  exact (map_finset_sup f ..).symm.trans ((congrArg f h).trans (v.lft_top ..))

variable (p : Period v T)
include p

lemma independent (A : Reg R) : Finset.univ.SupIndep fun i =>
    sp v T (Z ⊗ᵣ A).b ((w.spoke i).tensor ⊤) := by
  refine Finset.supIndep_of_sum_le_rk_sup rk_sb_bot ?_
  have j : sp v T (Z ⊗ᵣ A).b (w.spin (fun _ => ⊤)) = ⊤ := by
    rw [spin_top]; exact Specialization.sp_top ..
  rw [h.full, ← j]
  simp only [p.rk_sp, ← Finset.mul_sum, spin, (w.independent A).rk_sup rk_bot, le_refl]

lemma sp_spin (X : ι → A.Cut) :
    sp v T (Z ⊗ᵣ A).b (w.spin X) = Finset.univ.sup (fun i =>
      sp v T (Z ⊗ᵣ A).b ((w.spoke i).tensor (X i))) := by
  refine (eq_of_le_of_rk_ge (Finset.sup_le fun i _ => ?_) ?_).symm
  · exact v.canSpec.sp_mono _ _ _ (Finset.le_sup (f := fun i => (w.spoke i).tensor (X i))
      (Finset.mem_univ i))
  rw [((h.independent p A).mono _).rk_sup rk_sb_bot]
  · rw [p.rk_sp, spin, ((w.independent A).mono _).rk_sup rk_bot]
    · simp only [p.rk_sp, ← Finset.mul_sum, le_refl]
    · exact fun _ _ => Sb.tensor_mono le_rfl le_top
  exact fun _ _ => v.canSpec.sp_mono _ _ _ (Sb.tensor_mono le_rfl le_top)

lemma exactJoin {X Y : ι → A.Cut} (g : ∀ i, ExactJoin v T A.b (X i) (Y i)) :
    ExactJoin v T (Z ⊗ᵣ A).b (w.spin X) (w.spin Y) := by
  unfold ExactJoin
  rw [← spin_sup, h.sp_spin p, h.sp_spin p, h.sp_spin p]
  simp_rw [Sb.tensor_sup]
  have hw := fun i => show ExactJoin v T (Z ⊗ᵣ A).b ((w.spoke i).tensor _) _ from
    (ExactJoin.of_le le_rfl).tensor (g i)
  unfold ExactJoin at hw
  simp_rw [hw]
  apply eq_of_forall_ge_iff
  intro c
  simp [forall_and]

lemma joint {F G : ι → BS A} (g : ∀ i, Joint v T A.b (F i).s (G i).s) :
    Joint v T (Z ⊗ᵣ A).b (w.steer F).s (w.steer G).s :=
  fun t u => h.exactJoin p fun i => g i t u

end Wheel.Vibrant
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
