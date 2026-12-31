module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.RayWave
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.WaveOps
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RadialGauge

/-!
# Crossing and symmetry

The rare endpoint transports across time zero; its adjoint multiplier
also acts by decay. Sending the negative time to zero (holding positive
time fixed) yields symmetry, hence the crossing monotonicity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open _root_.MeasureTheory Kernel
open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D]
  [Setup D] [AtInfinity D]

variable {E : Experiments D} {F : RealField D G} {c : ℝ → G} {d : UDual G → ℝ}

attribute [local irreducible] score

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma ray_neg (hc : Phase c) (l : kerTime D) (t) (g) :
    ray F c l (-t) g = Real.exp (-t) * ray F c l⁻¹ t g⁻¹ := by
  have n : (F.n : ℝ) ≠ 0 := by exact_mod_cast F.pos.ne'
  unfold ray RealField.tap
  rw [F.reversal g, time_addr, inv_addr, neg_neg, mul_pow,
    ← Real.exp_nat_mul, mul_div_cancel₀ t n, mul_inv, ← Real.exp_neg]
  congr 1
  rw [← F.gauge (c t * g⁻¹), inv_mul_cancel_right, hc.central,hc.neg,mul_inv_cancel_right]

variable [T2Space G] [RowPW G]

private lemma rare_matrix (h : Model E F c d) {m : Mean G} {u} (hu : 0 ≤ u)
    (r : (F.kernel.twist c).Rare u m) (X) (w : (F.kernel.twist c).Wide X) :
    matrix X m = Real.exp (-d X * u) • 1 := by
  obtain ⟨f,right,_,nz⟩ := w
  obtain ⟨M,one⟩ := Kernel.normalize nz
  have e := h.good.extract_rare X right M hu r
  rw [one,one_smul,h.radial.decay X right hu,smul_mul_assoc,← Complex.coe_smul, map_smul, one] at e
  rw [e,smul_eq_mul,mul_one,Complex.coe_smul]

private lemma Model.cross (h : Model E F c d) {t a} (ht : 0 < t) (ha : 0 < a)
    (l : kerTime D) (x) :
    Real.exp (-a) * ray F c l⁻¹ (t+2*a) x⁻¹ ≤ ray F c l t x := by
  have hu : 0 ≤ t + a := by linarith
  obtain ⟨m,r⟩ := h.good.rare hu
  obtain ⟨L,_,B⟩ := Bumps.exists (l:D)
  have n : -a ≠ 0 := by linarith
  have tl := (h.angle B n (continuous_const (y:=x))
    continuous_id).expect m
  have tr := (h.angle B ht.ne' continuous_id (continuous_const (y:=1))).eval x
  have w := (h.wave l⁻¹).swirl ha hu (rare_matrix h hu r)
  have e : ray F c l⁻¹ (t + 2*a) x⁻¹ =
      m.expect fun g => ray F c l⁻¹ a (x⁻¹ * g) := by
    rw [show t + 2*a = a+(t+a) by ring,← w]
  rw [e, ← Mean.expect_const_mul]
  simp only [id_eq,inv_one,one_mul,ray_neg h.phase,mul_inv_rev,inv_inv] at tl tr
  refine le_of_tendsto_of_tendsto tl tr ?_
  filter_upwards [B.test ((isOpen_allowed ..).mem_nhds (allowedAngle l n)),
    B.test ((isOpen_allowed ..).mem_nhds (allowedAngle l ht.ne'))] with f hf hf'
  have p := r 1 (Real.exp (-a)) zero_lt_one (Real.exp_pos _) f hf
  rw [← Real.exp_add,add_neg_cancel_right] at p
  simpa using p hf' x 1

lemma Model.symmetry (h : Model E F c d) {t} (ht : 0 < t) (l) (g) :
    ray F c l t g = ray F c l⁻¹ t g⁻¹ := by
  have w (l) (g) : ray F c l⁻¹ t g⁻¹ ≤ ray F c l t g := by
    let f a := Real.exp (-a) * ray F c l⁻¹ (t+2*a) g⁻¹
    have cf : ContinuousAt f 0 := ContinuousAt.mul (by fun_prop)
      (continuous_ray h.phase.continuous continuous_const (by fun_prop)
        continuous_const (by simpa using ht.ne'))
    have b := le_of_tendsto (cf.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
      (Eventually.mono self_mem_nhdsWithin (fun _ ha => h.cross ht ha l g))
    simpa [f] using b
  exact le_antisymm (by simpa using w l⁻¹ g⁻¹) (w l g)

lemma Model.rays (h : Model E F c d) :
    Rays F c (F.kernel.twist c).Wide d where
  wave := h.wave
  symmetry := fun _ ht => h.symmetry ht
  shell l := by
    refine ⟨?_, fun he => (ray_far F c he).mono (fun _ r => r l)⟩
    intro t a ht ha g
    rw [h.symmetry (by positivity : 0 < t + 2*a)]
    exact h.cross ht ha _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
