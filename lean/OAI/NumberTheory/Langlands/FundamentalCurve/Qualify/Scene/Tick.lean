module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Local
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Approx
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.ControlProof
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Meter steps in local readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


open _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable (s : Scene t C v) (Z : Gate L) {A : R.N}
variable [GermAPI]

theorem tick_here (z) (g) : s.here Z z (tick D A g) =
    v.γ.mark (R.ofN A) (depth Z z) (g z * scale z) := JetLaw.Probe.window_mark ..


variable (A)

theorem tick_anti (z) {f g : Profile G} (le : f z ≤ g z) :
    s.here Z z (tick D A g) ≤ s.here Z z (tick D A f) := by
  rw [tick_here, tick_here]
  exact v.γ.mark_anti _ _ (mul_le_mul_of_nonneg_right le (scale_pos z).le)

theorem tick_rk {f} (h : f ≤ Z.1.profile (G := G)) (z) :
    rk (s.here Z z (tick D A f)) =
      (depth Z z - f z * scale z) * (R.ofN A).rank := by
  have h₁ : 0 ≤ f z * scale z := mul_nonneg (f.nonneg z) (scale_pos z).le
  have h₂ : f z * scale z ≤ depth Z z :=
    mul_le_mul_of_nonneg_right (h z) (scale_pos z).le
  rw [tick_here, ReturnGerm.rk_mark, max_eq_left (h₁.trans h₂),
    min_eq_right h₂, max_eq_left h₁]

theorem δ_tick {f g : Profile G} (hf : f ≤ Z.1.profile) (hg : g ≤ Z.1.profile) :
    s.δ Z (tick D A f) (tick D A g) = t.mult * (dist f g * (R.ofN A).rank) := by
  rw [δ_eq, Profile.dist_eq, ← integral_mul_const]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun z => ?_))
  dsimp only
  rw [noise, div_eq_iff (scale_pos z).ne', Real.norm_eq_abs]
  wlog h : g z ≤ f z generalizing f g
  · rw [dist_comm, abs_sub_comm]; exact this hg hf (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  refine (rdist_of_le (s.tick_anti Z A z h)).trans ?_
  rw [s.tick_rk _ _ hf, s.tick_rk _ _ hg]
  ring

theorem tick_inf (f g) :
    s.δ Z (tick D A (f ⊓ g)) (tick D A f ⊔ tick D A g) = 0 := by
  apply s.δ_zero; intro z
  change _ = s.here Z z _ ⊔ s.here Z z _
  rw [tick_here, tick_here, tick_here, Profile.inf_apply]
  have m := v.γ.mark_anti (R.ofN A) (depth Z z)
  rcases le_total (f z) (g z) with h | h
  · rw [min_eq_left h]
    exact (sup_eq_left.mpr (m (mul_le_mul_of_nonneg_right h (scale_pos _).le))).symm
  · rw [min_eq_right h]
    exact (sup_eq_right.mpr (m (mul_le_mul_of_nonneg_right h (scale_pos _).le))).symm

theorem tick_sup (f g) :
    s.δ Z (tick D A (f ⊔ g)) (tick D A f ⊓ tick D A g) = 0 := by
  apply s.δ_zero; intro z
  change _ = s.here Z z _ ⊓ s.here Z z _
  rw [tick_here, tick_here, tick_here, Profile.sup_apply]
  have m := v.γ.mark_anti (R.ofN A) (depth Z z)
  rcases le_total (f z) (g z) with h | h
  · rw [max_eq_right h]
    exact (inf_eq_right.mpr (m (mul_le_mul_of_nonneg_right h (scale_pos _).le))).symm
  · rw [max_eq_left h]
    exact (inf_eq_left.mpr (m (mul_le_mul_of_nonneg_right h (scale_pos _).le))).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
