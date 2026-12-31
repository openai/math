module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Hear
import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Integration rules for response bounds -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.PressMark

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} (t : Tape P L)
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]

open _root_.MeasureTheory TimeGroup
variable {a b c : Profile G} {f : TimeGroup G → ℝ}

lemma size_split (a b c : Profile G) : size t a c = size t a b + size t b c := by
  unfold size
  ring

lemma tally_ae (f) (e : (c-a).toFun =ᵐ[kappa G] (b-a).toFun) :
    tally t a c f = tally t a b f := by
  unfold tally
  congr 1
  apply integral_congr_ae
  filter_upwards [e] with y ey using congrArg (· * f y) ey

lemma tally_self (a : Profile G) (f) : tally t a a f = 0 := by
  simp [tally]

lemma tally_const (le : a ≤ b) (r : ℝ) : tally t a b (fun _ => r) = size t a b * r := by
  rw [tally, integral_mul_const, ← Profile.mass, Profile.mass_sub_of_le le,
    size, mul_assoc]

private lemma ok (d : Profile G) (hf : Continuous f) :
    Integrable (fun z => d z * f z) (kappa G) :=
  (d.isSignal.mul_continuous hf).integrable

lemma tally_split (ab : a ≤ b) (bc : b ≤ c) (hf : Continuous f) :
    tally t a c f = tally t a b f + tally t b c f := by
  unfold tally
  rw [← mul_add, ← integral_add (ok (b-a) hf) (ok (c-b) hf)]
  simp_rw [Profile.coe_sub_of_le (ab.trans bc), Profile.coe_sub_of_le ab,
    Profile.coe_sub_of_le bc, Pi.sub_apply]
  congr 1; apply integral_congr_ae; filter_upwards with z; ring

lemma tally_back (le : a ≤ b) (r : ℝ) (hf : Continuous f) :
    tally t a b (fun z => r - f z) = size t a b * r - tally t a b f := by
  rw [← tally_const t le]
  simp_rw [tally, mul_sub]
  rw [integral_sub (ok (b-a) continuous_const) (ok (b-a) hf), mul_sub]

lemma tally_low (pos : 0 ≤ t.mult) (le : a ≤ b) (hf : Continuous f) (r : ℝ)
    (h : ∀ z, (b-a) z ≠ 0 → r ≤ f z) :
    size t a b * r ≤ tally t a b f := by
  rw [← tally_const t le]
  apply mul_le_mul_of_nonneg_left _ pos
  refine integral_mono (ok (b-a) continuous_const) (ok (b-a) hf) ?_
  intro z
  rcases ((b-a).nonneg_apply z).eq_or_lt with e|p
  · simp [e.symm]
  · exact mul_le_mul_of_nonneg_left (h z p.ne') p.le

end OAI.NumberTheory.Langlands.FundamentalCurve.PressMark
