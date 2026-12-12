module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorFrames
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.ROrbit

/-! Monodromy weight is determined by growth of the polarized metric along the nilpotent orbit. -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open MumfordTate.Spec Matrix Filter Asymptotics Groups

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

structure PolarizedOrbit (P : Pairing m) (N : Mat m) (F : Filtration m) : Prop where
  nil : IsNilpotent N
  skew : P.Skew N
  lowers : Lowers N F
  pos : ∀ᶠ Y in atTop, P.Positive (push (nilpotentOrbitMatrix N Y) F)

variable {P : Pairing m} {N : Mat m} {F : Filtration m}
variable {Q : Pairing n} {M : Mat n} {G : Filtration n}

open scoped Matrix.Norms.Operator in
lemma isUnit_nilpotentOrbitMatrix (N : Mat m) (Y : ℝ) : IsUnit (nilpotentOrbitMatrix N Y) :=
  NormedSpace.isUnit_exp ((Complex.I * Y) • N)

private lemma projections (r : PolarizedOrbit P N F) : ∃ R, ProjectsFil R F := by
  obtain ⟨Y,h⟩ := r.pos.exists
  have u := isUnit_nilpotentOrbitMatrix N Y
  have p := ProjectsFil.push h.proj (mat_inv_unit u)
  rw [← push_mul, mat_inv_mul u, push_one] at p
  exact ⟨_,p⟩

lemma PolarizedOrbit.mem_monodromyWeight_iff_isBigO (r : PolarizedOrbit P N F) (a : ℤ) (v : m → ℂ) :
    v ∈ mw N a ↔
      (fun Y => star v ⬝ᵥ P.H (push (nilpotentOrbitMatrix N Y) F) *ᵥ v) =O[atTop] fun Y => Y ^ (a : ℝ) := by
  obtain ⟨R,h⟩ := projections r
  obtain ⟨c,hc⟩ := eventually_atTop.1 r.pos
  have shift' (y : Unit → ℝ) : shift (fun _ => N) (imVec y) = nilpotentOrbitMatrix N (y ()) := by
    simp [shift, pencil, imVec, nilpotentOrbitMatrix]
  have o : Orbit P (fun _ : Unit => N) ⟨R,1⟩ c := {
    nil _ := r.nil
    comm _ _ := .refl _
    skew _ := r.skew
    valid := h.valid
    pos y hy := by rw [Fr.fil_atY, shift', h.fil]; exact hc _ (hy ()).le
    lowers _ := by rw [h.fil]; exact r.lowers
  }
  simpa [lin, pencil, Orbit.H, Orbit.ray, Fr.fil_atY, shift', h.fil] using
    (o.single (u := fun _ => 1) (fun _ => one_pos)).criterion a v

lemma PolarizedOrbit.tensor (r : PolarizedOrbit P N F) (s : PolarizedOrbit Q M G) :
    PolarizedOrbit (tensorPairing P Q) (kroneckerSum N M) (tensorFiltration F G) where
  nil := isNilpotent_kroneckerSum r.nil s.nil
  skew := tensorPairing_skew r.skew s.skew
  lowers := lowers_tensorFiltration r.lowers s.lowers
  pos := by
    filter_upwards [r.pos, s.pos] with Y hr hs
    rw [nilpotentOrbitMatrix_kroneckerSum, push_tensorFiltration]
    exact tensorPairing_positive hr hs

lemma PolarizedOrbit.vecTensor_mem_monodromyWeight (r : PolarizedOrbit P N F) (s : PolarizedOrbit Q M G) (i j : ℤ)
    (v : m → ℂ) (u : n → ℂ) (hv : v ∈ mw N i) (hu : u ∈ mw M j) :
    vecTensor v u ∈ mw (kroneckerSum N M) (i+j) := by
  rw [r.mem_monodromyWeight_iff_isBigO] at hv
  rw [s.mem_monodromyWeight_iff_isBigO] at hu
  rw [(r.tensor s).mem_monodromyWeight_iff_isBigO]
  apply (hv.mul hu).congr'
  · filter_upwards [r.pos, s.pos] with Y hr hs
    rw [nilpotentOrbitMatrix_kroneckerSum, push_tensorFiltration, tensorPairing_metric_vecTensor hr hs]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    rw [Int.cast_add, Real.rpow_add hY]


/-! ## Consequence for frame growth -/

private lemma norm_sq_invFrame_mulVec_le {p} {S : GL m ℂ} (s : PolarizedFlagFrame P F p S.val) (v : m → ℂ) (i) :
    ‖((S⁻¹).val *ᵥ v) i‖ ^ 2 ≤ ‖star v ⬝ᵥ P.H F *ᵥ v‖ := by
  obtain ⟨x,rfl⟩ := mat_surj s.isUnit v
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec, adjoint_dot,
    mulVec_mulVec, mulVec_mulVec, s.metric, one_mulVec]
  rw [show star x ⬝ᵥ x = ((∑ j, ‖x j‖ ^ 2 : ℝ) : ℂ) by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun _ _ => Complex.conj_mul' _]
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ∑ j, ‖x j‖ ^ 2)]
  exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma PolarizedOrbit.invFrame_column_bound (r : PolarizedOrbit P N F) (a : ℤ) (j : m)
    (h : Pi.single j 1 ∈ mw N a) :
    ∃ C : ℝ, ∀ᶠ Y in atTop, ∀ p (S : GL m ℂ),
      PolarizedFlagFrame P (push (nilpotentOrbitMatrix N Y) F) p S.val →
        ∀ i, ‖(S⁻¹).val i j‖ * Y ^ (-(a : ℝ) / 2) ≤ C := by
  obtain ⟨C, hC, hb⟩ := ((r.mem_monodromyWeight_iff_isBigO a _).mp h).exists_nonneg
  refine ⟨Real.sqrt C, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hb.bound] with Y hY hm
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hY.le _)] at hm
  intro p S s i
  have he := (norm_sq_invFrame_mulVec_le s (Pi.single j 1) i).trans hm
  rw [mulVec_single_one] at he
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, ← Real.rpow_mul_natCast hY.le]
  refine (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hY.le _)).trans ?_
  rw [mul_assoc, ← Real.rpow_add hY]
  push_cast
  rw [show (a : ℝ) + -a / 2 * 2 = 0 by ring, Real.rpow_zero, mul_one]



open Topology

section lifted

variable {ι m : Type} [Fintype ι] [Fintype m] [DecidableEq m]
variable {x : ι → ℂ} {B : PuncturedLineFamily x} {W : PuncturedLineVariation B m}

lemma PolarizedNilpotentLift.eventually_antipodal (f : PolarizedNilpotentLift W) {t} (ht : B.AvoidsPole x t) :
    ∃ R : ℝ, ∀ᶠ z : (ι → ℂ) × ℂ in 𝓝 (x,t), ∀ Y, R ≤ Y →
      ∀ p : Path (0 : ℂ) z.2, B.Valid z.1 p → Antipodal f.Q (- (f.d : ℤ))
        (push (nilpotentOrbitMatrix f.N Y) (W.hodgeFiltration z.1 p.toContinuousMap)) := by
  obtain ⟨r, hr, hs⟩ := ht.eventually_shallow_nhds
  obtain ⟨c, hc⟩ := f.polarized
  refine ⟨c * (r+1), ?_⟩
  filter_upwards [hs,(continuous_fst.tendsto (x,t)).eventually hc] with z hs hc
  exact fun Y hY p hp => hc _ hp.mark r hr (by simpa using hs) Y hY

lemma PolarizedNilpotentLift.polarizedOrbit (f : PolarizedNilpotentLift W) {t} {p : Path (0 : ℂ) t} (hp : B.Valid x p) :
    PolarizedOrbit f.Q f.N (W.hodgeFiltration x p.toContinuousMap) where
  nil := f.nil
  skew := f.skew
  lowers := f.lowers _ _ hp.mark
  pos := by
    obtain ⟨R,h⟩ := f.eventually_antipodal hp.target
    filter_upwards [eventually_ge_atTop R] with Y hY
    exact (h.self_of_nhds Y hY p hp).1

end lifted

end OAI.NumberTheory.Transcendence.IteratedPeriods
