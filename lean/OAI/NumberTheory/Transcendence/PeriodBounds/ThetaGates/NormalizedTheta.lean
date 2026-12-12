module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.TripleProduct
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PlaneCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MeshEstimates
import OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.ThetaNorm

/-!
# Normalized theta values

Jacobi addition in label coordinates, holomorphy and shift laws (§F9).
Compact distortion bounds.
-/

@[expose] public section
noncomputable section

open Metric Filter Set
open scoped Matrix MatrixGroups Topology UpperHalfPlane Real

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open ModularForm

/-! ## Elementary formulas -/

-- Adapting Vec.det_bool (inline to avoid dependency)
lemma det_bool (g : Matrix Bool Bool ℂ) :
    g.det = g false false * g true true - g false true * g true false := by
  rw [← Matrix.det_submatrix_equiv_self finTwoEquiv g, Matrix.det_fin_two]
  rfl

lemma Z_smul (τ) (a : ℝ) (v) : Z τ (a • v) = a * Z τ v := map_smul (basis τ) a v

lemma Z_double (τ) (v) : Z τ ((2:ℝ) • v) = 2 * Z τ v := by rw [Z_smul, Complex.ofReal_ofNat]

lemma theta_ne_iff (τ v) : theta τ (Z τ v) ≠ 0 ↔ v ∉ range inc := by
  have : Function.Injective (Z τ) := (basis τ).injective
  simp [theta_zero, this.eq_iff, eq_comm (a := v)]

lemma odd_ne_iff (τ v) : oddNorm τ v ≠ 0 ↔ v ∉ range inc := by
  rw [← theta_ne_iff τ]
  simp [oddNorm,eta_ne,e_ne]

/-! ## Determinant -/

lemma addition_norm (τ v w) :
    evenNorm τ (v+w) false * evenNorm τ (v-w) true -
      evenNorm τ (v+w) true * evenNorm τ (v-w) false =
    oddNorm τ ((2:ℝ) • v) * oddNorm τ ((2:ℝ) • w) := by
  unfold evenNorm oddNorm
  simp_rw [Z_add,Z_sub,Z_double,div_mul_div_comm]
  rw [mul_mul_mul_comm (e _) (even _ _ false), mul_mul_mul_comm (e _) (even _ _ true),
    ← sub_div, ← mul_sub, addition, mul_mul_mul_comm (e _) (theta _ _),
    ← e_add, ← e_add]
  congr 3
  simp
  ring

lemma raw_det (τ v w) :
    (raw τ v w).det =
      oddNorm τ ((2:ℝ) • v) * oddNorm τ ((2:ℝ) • w) / oddNorm τ v ^ 4 := by
  rw [det_bool, raw]
  have b : bracket v (-w) = -bracket v w := by simp [bracket]; ring
  simp [sign, ← sub_eq_add_neg, b]
  simp_rw [div_mul_div_comm]
  rw [mul_mul_mul_comm (e _) (evenNorm _ _ false), mul_mul_mul_comm (e _) (evenNorm _ _ true),
    ← sub_div, ← mul_sub, addition_norm, ← e_add, add_neg_cancel, e_zero, one_mul, ← pow_add]

/-! ## Removing the real coordinates -/

lemma raw_phase (τ v w σ) :
    e (bracket v (sign σ • w)) *
      e ((v + sign σ • w) true * Z τ (v + sign σ • w)) =
    e (2 * sign σ * w true * Z τ v + w true * Z τ w) *
      e (v true * Z τ v / 2) ^ 2 := by
  rw [← e_add, ← e_nat_mul, ← e_add]
  congr 1
  cases σ <;> simp [sign,bracket,Z] <;> ring

lemma raw_eq (τ v w σ j) : raw τ v w σ j = rawZ τ (Z τ v) w σ j := by
  rw [raw, Matrix.of_apply, evenNorm, oddNorm, rawZ, ← mul_div_assoc,
    ← mul_assoc, raw_phase, Z_add, Z_smul]
  field_simp [eta_ne,e_ne]

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}
  {τ : X → ℍ}

lemma analytic_Z (h : AnalyticAt ℂ (fun y => (τ y : ℂ)) x) (v) :
    AnalyticAt ℂ (fun y => Z (τ y) v) x := by unfold Z; fun_prop

lemma analytic_oddNorm (h : AnalyticAt ℂ (fun y => (τ y : ℂ)) x) (v) :
    AnalyticAt ℂ (fun y => oddNorm (τ y) v) x :=
  ((analytic_e ((analyticAt_const.mul (analytic_Z h v)).div_const)).mul
    (analytic_theta h (analytic_Z h v))).div (analytic_eta h) (eta_ne _)

lemma analytic_evenNorm (h : AnalyticAt ℂ (fun y => (τ y : ℂ)) x) (v j) :
    AnalyticAt ℂ (fun y => evenNorm (τ y) v j) x :=
  ((analytic_e (analyticAt_const.mul (analytic_Z h v))).mul
    (analytic_even j h (analytic_Z h v))).div (analytic_eta h) (eta_ne _)

lemma analytic_raw (h : AnalyticAt ℂ (fun y => (τ y : ℂ)) x) {v}
    (hv : v ∉ range inc) (w σ j) :
    AnalyticAt ℂ (fun y => raw (τ y) v w σ j) x :=
  (analyticAt_const.mul (analytic_evenNorm h _ j)).div ((analytic_oddNorm h v).pow _)
    (pow_ne_zero _ ((odd_ne_iff ..).mpr hv))

end

lemma rawZ_holo {τ z} (h : theta τ z ≠ 0) (w σ j) :
    DifferentiableAt ℂ (fun u => rawZ τ u w σ j) z := by
  apply AnalyticAt.differentiableAt
  exact (analytic_e (by fun_prop)).mul ((analyticAt_const.mul
    (analytic_even j analyticAt_const (by fun_prop))).div
      (((theta_holo _).analyticAt z).pow _) (pow_ne_zero _ h))

lemma rawZ_meromorphic (τ w σ j) : Meromorphic (fun z => rawZ τ z w σ j) :=
  fun z => (analytic_e (by fun_prop)).meromorphicAt.mul
    ((analyticAt_const.mul (analytic_even j analyticAt_const (by fun_prop))).meromorphicAt.div
      (((theta_holo _).analyticAt z).pow _).meromorphicAt)

/-! ## Translation -/

def signStep (t : Plane ℤ) := t false + t true + t false * t true

lemma odd_shift (τ v t) :
    oddNorm τ (v + inc t) =
      e ((bracket (inc t) v + signStep t)/2 : ℝ) * oddNorm τ v := by
  have eq : Z τ (inc t) = (t false:ℂ) + τ * t true := by simp [Z,inc]
  rw [oddNorm, oddNorm, Z_add, eq, theta_shift, ← mul_div_assoc,
    ← mul_assoc, ← e_add, ← mul_assoc, ← e_add]
  congr 3
  simp [inc,Z,bracket,signStep]
  ring

lemma odd_shift_sq (τ v t) :
    oddNorm τ (v + inc t) ^ 2 =
      e (bracket (inc t) v) * oddNorm τ v ^ 2 := by
  rw [odd_shift, mul_pow, ← e_nat_mul]
  congr 1
  exact e_eq_int (signStep t) (by push_cast; ring)

def halfPhase (h : Plane ℝ) (j : Bool) := (j.toNat:ℝ)*h false + h false*h true

lemma even_half (τ v) (h : Plane ℝ) (i j : Bool)
    (ha : ∃ a : ℤ, 2 * h false = a)
    (hi : ∃ b : ℤ, j.toNat + 2 * h true = i.toNat + 2 * (b:ℝ)) :
    evenNorm τ (v+h) j = e (bracket h v + halfPhase h j : ℝ) * evenNorm τ v i := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hi
  rw [evenNorm, evenNorm, ← mul_div_assoc, ← mul_assoc, ← e_add, even, even,
    ← (Equiv.addRight b).tsum_eq (evenTerm τ _ i), ← tsum_mul_left, ← tsum_mul_left]
  refine congrArg (· / _) (tsum_congr fun n => ?_)
  have k : 2*(((Equiv.addRight b n):ℤ):ℂ) + i.toNat = 2*n + (j.toNat:ℂ) + 2*h true := by
    rw [Equiv.coe_addRight, Int.cast_add]
    exact_mod_cast (show 2*((n:ℝ)+b)+i.toNat = 2*n + (j.toNat:ℝ) + 2*h true by linarith)
  rw [evenTerm, evenTerm, k, ← e_add, ← e_add, Z_add]
  refine e_eq_int (n*a) ?_
  have : 2 * (h false:ℂ) = a := by exact_mod_cast ha
  rw [Pi.add_apply, Int.cast_mul, ← this]
  unfold Z bracket halfPhase
  push_cast
  ring

lemma even_shift (τ v t j) :
    evenNorm τ (v+inc t) j = e (bracket (inc t) v) * evenNorm τ v j := by
  rw [even_half _ _ _ j j ⟨2*t false,by simp [inc]⟩ ⟨t true,rfl⟩]
  congr 1
  exact e_eq_int (j.toNat*t false + t false*t true) (by simp [halfPhase,inc])

lemma raw_shift (τ v t w σ j) :
    raw τ (v + inc t) w σ j =
      e (sign σ * bracket (inc t) ((2:ℝ) • w) : ℝ) * raw τ v w σ j := by
  simp only [raw, Matrix.of_apply, odd_shift_sq]
  rw [add_right_comm v, even_shift, ← mul_assoc, mul_div_mul_comm, ← e_add]
  rw [mul_div_assoc, ← mul_assoc, ← e_add, ← e_sub]
  congr 2
  simp [bracket]
  ring

lemma raw_half (τ v w) (h : Plane ℝ) (σ i j : Bool)
    (ha : ∃ a : ℤ, 2 * h false = a) (hc : ∃ c : ℤ, 2 * h true = c)
    (hi : ∃ b : ℤ, j.toNat + 2 * h true = i.toNat + 2 * (b:ℝ)) :
    raw τ v (w+h) σ j =
      e (bracket h w + halfPhase h j : ℝ) * raw τ v w σ i := by
  simp only [raw, Matrix.of_apply, smul_add]
  rw [← add_assoc, even_half _ _ _ i j, ← mul_assoc, ← e_add, ← mul_div_assoc,
    ← mul_assoc, ← e_add]
  · congr 2
    cases σ
    · congr 1; simp [bracket,sign]; ring
    · obtain ⟨a,ha⟩ := ha
      apply e_eq_int (-(j.toNat*a))
      have eq : 2 * (h false:ℂ) = a := by exact_mod_cast ha
      simp [bracket,halfPhase,sign, ← eq]
      ring
  · obtain ⟨a,ha⟩ := ha
    cases σ
    · exact ⟨a,by simpa [sign] using ha⟩
    · exact ⟨-a,by simp [sign,ha]⟩
  · obtain ⟨b,hb⟩ := hi
    obtain ⟨c,hc⟩ := hc
    cases σ
    · exact ⟨b,by simpa [sign] using hb⟩
    · exact ⟨b-c,by simp [sign]; linarith⟩

lemma norm_e (z : ℂ) : ‖e z‖ = Real.exp (-(2 * π * z.im)) :=
  OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.norm_ex _

lemma norm_e_real (x : ℝ) : ‖e x‖ = 1 := by simp [norm_e]

lemma norm_odd_shift (τ v t) : ‖oddNorm τ (v + inc t)‖ = ‖oddNorm τ v‖ := by
  rw [odd_shift, norm_mul, norm_e_real, one_mul]

lemma norm_even_shift (τ v t j) : ‖evenNorm τ (v + inc t) j‖ = ‖evenNorm τ v j‖ := by
  rw [even_shift, norm_mul, norm_e_real, one_mul]

/-! ## Distortion

Compare also ShortCalibration.Potential for log-estimates adapted to a cusp rather
than compact sets.
-/

section
variable {X : Type*} [TopologicalSpace X] {τ : X → ℍ} {v : X → Plane ℝ} {z : X → ℂ}

lemma cont_Z (ht : Continuous τ) (hv : Continuous v) :
    Continuous (fun x => Z (τ x) (v x)) := by unfold Z; fun_prop

lemma cont_e (hz : Continuous z) : Continuous (fun x => e (z x)) :=
  (continuous_iff_continuousAt.mpr fun w => (e_analytic w).continuousAt).comp hz

lemma cont_eta (ht : Continuous τ) : Continuous (fun x => eta (τ x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (differentiableAt_eta_of_mem_upperHalfPlaneSet
    (τ x).2).continuousAt.comp (f := fun x => (τ x : ℂ))
    (UpperHalfPlane.continuous_coe.comp ht).continuousAt

lemma cont_flare (ht : Continuous τ) : Continuous (fun x => flare (τ x)) :=
  continuous_const.mul ((cont_eta ht).pow _)

lemma cont_two_theta (ht : Continuous τ) (hz : Continuous z) :
    Continuous (fun x => OAI.NumberTheory.Transcendence.MixedTate.Elliptic.theta (τ x) (z x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.joint_theta (τ x) (z x)).ana.continuousAt.comp
    (f := fun x => ((τ x : ℂ), z x))
    (((UpperHalfPlane.continuous_coe.comp ht).prodMk hz).continuousAt)

lemma cont_theta (ht : Continuous τ) (hz : Continuous z) :
    Continuous (fun x => theta (τ x) (z x)) := by
  simp_rw [theta_bridge]
  exact (cont_flare ht).mul (cont_two_theta ht hz)

lemma cont_even (ht : Continuous τ) (hz : Continuous z) (j : Bool) :
    Continuous (fun x => even (τ x) (z x) j) := by
  simp_rw [even_j]
  refine (cont_e (by fun_prop)).mul ?_
  let F (x : X) := (2*z x + j.toNat * (τ x : ℂ), 2*(τ x : ℂ))
  have hf : Continuous F := by unfold F; fun_prop
  exact continuous_iff_continuousAt.mpr fun x =>
    (j_analytic (p := F x) (by simpa [F] using (τ x).2)).continuousAt.comp hf.continuousAt

lemma cont_evenNorm (ht : Continuous τ) (hv : Continuous v) (j : Bool) :
    Continuous (fun x => evenNorm (τ x) (v x) j) := by
  have := cont_Z ht hv
  exact ((cont_e (by fun_prop)).mul (cont_even ht this j)).div (cont_eta ht) (fun _ => eta_ne _)

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic in
lemma cont_unit (ht : Continuous τ) (hz : Continuous z) :
    Continuous (fun x => thetaUnit (τ x) (z x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : z x = 0
  · have : Joint thetaUnit (τ x) (z x) := h.symm ▸ joint_thetaUnit (τ x)
    exact this.ana.continuousAt.comp
      (f := fun x => ((τ x : ℂ), z x))
      (((UpperHalfPlane.continuous_coe.comp ht).prodMk hz).continuousAt)
  · refine ((cont_two_theta ht hz).continuousAt.div hz.continuousAt h).congr ?_
    filter_upwards [hz.continuousAt.eventually_ne h] with y hy
    simp only [Pi.div_apply]
    rw [theta_factor, mul_div_cancel_left₀ _ hy]

end

def oddUnit (τ : ℍ) (v : Plane ℝ) :=
  e (v true * Z τ v / 2) * flare τ * OAI.NumberTheory.Transcendence.MixedTate.Elliptic.thetaUnit τ (Z τ v) / eta τ

lemma cont_oddUnit :
    Continuous (fun x : ℍ × Plane ℝ => oddUnit x.1 x.2) := by
  have hz := cont_Z (X := ℍ × Plane ℝ) continuous_fst continuous_snd
  exact (((cont_e (by fun_prop)).mul (cont_flare continuous_fst)).mul
    (cont_unit continuous_fst hz)).div (cont_eta continuous_fst) (fun _ => eta_ne _)

lemma odd_factor (τ v) : oddNorm τ v = Z τ v * oddUnit τ v := by
  rw [oddNorm, theta_bridge, OAI.NumberTheory.Transcendence.MixedTate.Elliptic.theta_factor, oddUnit]
  ring

lemma oddUnit_ne (τ v) (hv : ‖v‖ = gap v) : oddUnit τ v ≠ 0 := by
  by_cases h : v = 0
  · subst v
    simp [oddUnit, Z_zero, e_ne, OAI.NumberTheory.Transcendence.MixedTate.Elliptic.thetaUnit_zero, flare_ne, eta_ne]
  · have : oddNorm τ v ≠ 0 :=
      (odd_ne_iff ..).mpr (gap_pos.mp (hv ▸ (norm_pos_iff.mpr h)))
    rw [odd_factor] at this
    exact right_ne_zero_of_mul this

lemma distortion (K : Set ℍ) (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ K, ∀ v,
      C⁻¹ * gap v ≤ ‖oddNorm τ v‖ ∧ ‖oddNorm τ v‖ ≤ C * gap v ∧
      ∀ j, ‖evenNorm τ v j‖ ≤ C := by
  have cp : IsCompact {v : Plane ℝ | ‖v‖ = gap v} :=
    (isCompact_closedBall 0 (1/2)).of_isClosed_subset
      (isClosed_eq continuous_norm (continuous_infDist_pt _)) fun v hv =>
        mem_closedBall_zero_iff.mpr (le_trans (le_of_eq hv) (gap_le_half v))
  obtain ⟨B,B1,hB⟩ := basis_bound hK
  have em := continuous_pi fun j => cont_evenNorm (X := ℍ × Plane ℝ) continuous_fst continuous_snd j
  obtain ⟨A,hA⟩ := ((hK.prod cp).image_of_continuousOn
    ((cont_oddUnit.norm.continuousOn.sup
      (cont_oddUnit.norm.continuousOn.inv₀
        (fun x hx => norm_ne_zero_iff.mpr (oddUnit_ne _ _ hx.2)))).sup em.norm.continuousOn)).bddAbove
  let R := max A 1
  have R1 : 1 ≤ R := le_max_right ..
  have C1 : 1 ≤ R*B := one_le_mul_of_one_le_of_one_le R1 B1
  have R0 : 0 ≤ R := by positivity
  refine ⟨_, C1, fun τ hτ v => ?_⟩
  obtain ⟨n,hn⟩ := gap_attains v
  let u := v - inc n
  have uv : u + inc n = v := sub_add_cancel ..
  rw [← uv, gap_shift, norm_odd_shift]
  have hu : ‖u‖ = gap u := by rw [← gap_shift u n, uv, hn, dist_eq_norm]
  have hr := le_trans (hA ⟨(τ,u), ⟨hτ, hu⟩, rfl⟩) (show A ≤ R from le_max_left ..)
  obtain ⟨⟨pos,neg⟩,en⟩ :
      (‖oddUnit τ u‖ ≤ R ∧ ‖oddUnit τ u‖⁻¹ ≤ R) ∧ ‖evenNorm τ u‖ ≤ R := by
    simpa only [max_le_iff, Pi.inv_apply] using hr
  rw [← hu,odd_factor,norm_mul]
  refine ⟨?_,?_, fun j => ?_⟩
  · rw [inv_mul_le_iff₀ (zero_lt_one.trans_le C1)]
    calc
      _ = ‖(basis τ).symm (Z τ u)‖ := congrArg norm ((basis τ).symm_apply_apply u).symm
      _ ≤ B * ‖Z τ u‖ := (basis τ).symm.toContinuousLinearMap.le_of_opNorm_le (hB τ hτ).2 _
      _ ≤ R * ‖oddUnit τ u‖ * (B * ‖Z τ u‖) :=
        le_mul_of_one_le_left (by positivity) ((inv_le_iff_one_le_mul₀
          (norm_pos_iff.mpr (oddUnit_ne τ u hu))).mp neg)
      _ = _ := by ring
  · rw [mul_comm, mul_assoc]
    gcongr
    exact (basis τ).toContinuousLinearMap.le_of_opNorm_le (hB τ hτ).1 u
  · rw [norm_even_shift]
    exact ((norm_le_pi_norm _ j).trans en).trans (le_mul_of_one_le_right R0 B1)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
