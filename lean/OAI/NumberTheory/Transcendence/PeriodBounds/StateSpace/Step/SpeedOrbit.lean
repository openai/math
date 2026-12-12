module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Speed
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SpeedShear
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.ComplexTensor
public import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.Norm
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LipschitzComposition

/-!
# Locally Lipschitz orbit

*Arithmetic estimates* §E.6. Using the PeriodRelations SVD and pitch bound; see there also for
other orbit arguments with SVD.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace MaxwellSpeed

open Matrix OAI.NumberTheory.Transcendence.Schanuel.Spectrum

variable {κ : Type} [Fintype κ] [DecidableEq κ]

section
open scoped Matrix.Norms.L2Operator

lemma relative {g : Matrix κ κ ℂ} (hg : g.det ≠ 0) {C : ℝ} (le : ‖g⁻¹‖ ≤ C)
    (h : Matrix κ κ ℂ) :
    ‖g⁻¹ * h‖ ≤ Real.exp (C * dist g h) := by
  calc
    _ = ‖g⁻¹ * (h - g) + 1‖ := by rw [Matrix.mul_sub, nonsing_inv_mul _ hg.isUnit, sub_add_cancel]
    _ ≤ ‖g⁻¹‖ * ‖h - g‖ + 1 :=
        (norm_add_le ..).trans (add_le_add (norm_mul_le ..)
          (norm_le_one (by simp)))
    _ ≤ C * dist g h + 1 := by rw [dist_comm, dist_eq_norm]; gcongr
    _ ≤ _ := Real.add_one_le_exp _

lemma pitch {g h : Matrix κ κ ℂ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    {C : ℝ} (lg : ‖g⁻¹‖ ≤ C) (lh : ‖h⁻¹‖ ≤ C)
    (s : LogSVD (g⁻¹ * h)) (j : κ) : |s.pitch j| ≤ C * dist g h :=
  s.abs_pitch_le (relative hg lg h)
    (by simp [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hh.isUnit, hg])
    (dist_comm h g ▸ relative hh lh g) j

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

def strike (x : ComplexState A t ι) (g : Matrix κ κ ℂ) : ComplexState A t (κ × ι) :=
  (x.cpower κ).label (mixMatrix ι g)

variable [ComplexFacts]

lemma keyed (x : ComplexState A t ι) (v : κ → ℝ) :
    strike x (keys v) = cpile (fun j => x.dial (v j)) := by
  rw [strike, mixMatrix_eq, keys, diagonal_kronecker]
  change label ((blockDiagonal _).submatrix Prod.swap Prod.swap) (cpile _) = _
  rw [label_cpile (by simp)]
  simp only [label_positive_scalar]

variable [TensorFacts]

lemma reading {x : ComplexState A t ι} (hx : x.Maxwell) {g : Matrix κ κ ℂ}
    (s : LogSVD g) :
    dist (strike x g) (x.cpower κ) ^ 2 = ∑ j : κ, dist x (x.dial (s.pitch j)) ^ 2 := by
  have hl := Rotor.nz s.mul_left
  have hk : (keys s.pitch).det ≠ 0 := by simp [det_keys]
  have hr := Rotor.nz s.mul_right
  have hp : (s.left * keys s.pitch).det ≠ 0 := by simp [hl,hk]
  conv_lhs =>
    rw [strike, s.eq_mul, mix_mul, label_mul (Rotor.mix_det _ hp) (Rotor.mix_det _ hr),
      hx _ s.mul_right, mix_mul, label_mul (Rotor.mix_det _ hl) (Rotor.mix_det _ hk)]
  conv_lhs => lhs; rhs; rw [← hx _ s.mul_left]
  rw [(isometry_label (Rotor.mix_det _ hl)).dist_eq, ← strike, keyed, dist_comm, cpower, sq_cpile]

lemma localLip [MaxwellFacts] [MaxwellDialLaw]
    {x : ComplexState A t ι} (hx : x.Maxwell) (hx' : x.Localized) :
    LocallyLipschitzOn {g : Matrix κ κ ℂ | g.det ≠ 0} (strike x) := by
  let B := 16 * t.width * √(Nat.card (ι × Bool))
  have nn : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) t.width_nonneg) (by positivity)
  intro a ha
  change a.det ≠ 0 at ha
  let C := ‖a⁻¹‖ + 1
  have Cp : 0 ≤ C := by unfold C; positivity
  refine ⟨⟨√(Fintype.card κ) * (B * C), by positivity⟩,
    {g | g.det ≠ 0 ∧ ‖g⁻¹‖ ≤ C}, ?_, LipschitzOnWith.of_dist_le_mul ?_⟩
  · refine inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ?_)
    exact (continuousAt_matrix_inv a (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ ha)).norm (ge_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  rintro g ⟨hg,lg⟩ h ⟨hh,lh⟩
  have hd : (g⁻¹ * h).det ≠ 0 := by simp [hg, hh]
  obtain ⟨s⟩ := LogSVD.nonempty (mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨_, mul_nonsing_inv _ hd.isUnit⟩)
  have e :
      dist (strike x g) (strike x h) = dist (strike x (g⁻¹ * h)) (x.cpower κ) := by
    rw [← (isometry_label (Rotor.mix_det ι hg)).dist_eq (strike x (g⁻¹ * h))]
    unfold strike
    rw [← label_mul (Rotor.mix_det _ hg) (Rotor.mix_det _ hd), ← mix_mul,
        mul_nonsing_inv_cancel_left _ _ hg.isUnit, dist_comm]
  change _ ≤ √(Fintype.card κ) * (B * C) * dist g h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [e, reading hx s, _root_.mul_assoc, mul_pow, Real.sq_sqrt (by positivity)]
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => pow_le_pow_left₀ dist_nonneg ?_ _
  refine (RMaxwell.dist_dial hx.real hx' _).trans ?_
  rw [_root_.mul_assoc B]
  exact mul_le_mul_of_nonneg_left ((min_le_left ..).trans (pitch hg hh lg lh s j)) nn

lemma vary [MaxwellFacts] [MaxwellDialLaw]
    {x : ComplexState A t ι} (hx : x.Maxwell) (hx' : x.Localized)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] Matrix κ κ ℂ) (s : Set E) (hs : ∀ g ∈ s, (f g).det ≠ 0) :
    LocallyLipschitzOn s (strike x ∘ f) :=
  SurfaceEnergy.MeshCosts.ll_comp (localLip hx hx')
    f.toContinuousLinearMap.lipschitzWith.locallyLipschitz.locallyLipschitzOn (fun _ => hs _)

end

open scoped Matrix.Norms.Frobenius
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable [TensorFacts] [MaxwellFacts] [ComplexFacts] [MaxwellDialLaw]

lemma Maxwell_lipschitz {x : ComplexState A t ι} (hx : x.Maxwell) (h : x.Localized)
      {κ : Type} [Fintype κ] [DecidableEq κ] :
    LocallyLipschitzOn {g : Matrix κ κ ℂ | g.det ≠ 0}
      (fun g => (x.cpower κ).label (mixMatrix ι g)) := by
  let l : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ := LinearMap.id
  have k := vary hx h l {g | g.det ≠ 0} (fun _ a => a)
  exact k

end

def raise : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℂ :=
  Complex.ofRealCLM.toLinearMap.mapMatrix

omit [Digit] in
lemma raise_det {g : Matrix κ κ ℝ} (hg : g.det ≠ 0) : (raise g).det ≠ 0 := by
  change (Complex.ofRealHom.mapMatrix g).det ≠ 0
  rw [← RingHom.map_det]; simp [hg]

variable [TensorFacts] [ActionFacts]

lemma strike_raise (x : StateSpace A t ι) {g : Matrix κ κ ℝ} (hg : g.det ≠ 0) :
    strike x.toComplex (raise g) = ((x.power κ).act (mixMatrix ι g)).toComplex := by
  have e : x.toComplex.cpower κ = (x.power κ).toComplex := by
    apply address_injective
    simp only [cpower, toComplex, address_cpile, address_reindex, address_power]
    exact Finset.prod_comm
  let f := (blockDiagonal (fun _ : Bool => mixMatrix ι g)).submatrix Prod.swap Prod.swap
  let r := Equiv.prodComm Bool (κ × ι)
  -- As Rotor.dream_cast, in these wire orders.
  have m : realify (mixMatrix ι (raise g)) = Matrix.reindex r r f := by
    have l : raise g = g.map Complex.ofReal := rfl
    ext ⟨⟨i,j⟩,b⟩ ⟨⟨k,u⟩,c⟩
    cases b <;> cases c <;>
      simp [l, f, r, blockDiagonal_apply, realify, mixMatrix_eq, Matrix.one_apply] <;>
        split <;> rfl
  have d : f.det ≠ 0 := by
    rw [← Matrix.det_reindex_self r, ← m]
    exact realify_det_ne (Rotor.mix_det _ (raise_det hg))
  rw [strike, e, label, m, toComplex, act_reindex d r, power,
    act_pile (fun _ => Rotor.mix_det ι hg)]
  rfl

omit [ActionFacts] [DecidableEq ι] in
lemma raise_dist (x y : StateSpace A t ι) :
    dist x y ≤ dist x.toComplex y.toComplex := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [toComplex, toComplex, (isometry_reindex _).dist_eq, power, power, sq_pile, Fintype.sum_bool]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable [MaxwellFacts] [ComplexFacts] [MaxwellDialLaw]

lemma RMaxwell_lipschitz {x : StateSpace A t ι} (hx : x.RMaxwell) (h : x.Localized)
      {κ : Type} [Fintype κ] [DecidableEq κ] :
    LocallyLipschitzOn {g : Matrix κ κ ℝ | g.det ≠ 0}
      (fun g => (x.power κ).act (mixMatrix ι g)) := by
  have hd : x.toComplex.Localized := localized_reindex (localized_pile fun _ => h) _
  let W := {g : Matrix κ κ ℝ | g.det ≠ 0}
  have lip := vary (RMaxwell.toComplex hx) hd (raise (κ := κ)) W (fun _ h => raise_det h)
  intro g hg
  obtain ⟨C,u,hu,b⟩ := lip hg
  refine ⟨C,u ∩ W,inter_mem hu self_mem_nhdsWithin, LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro a ⟨ha,da⟩ c ⟨hc,dc⟩
  refine (raise_dist _ _).trans ?_
  rw [← strike_raise _ da, ← strike_raise _ dc]
  exact b.dist_le_mul a ha c hc

end MaxwellSpeed

theorem MaxwellSpeedLaw.of_prerequisites [ActionFacts] [MaxwellFacts] [ComparatorFacts] [GradeFacts]
    [DialFacts] [DefectFacts] [TensorFacts] [ComplexFacts] [MaxwellDialLaw] : MaxwellSpeedLaw where
  Maxwell_lipschitz := MaxwellSpeed.Maxwell_lipschitz
  Maxwell_shear_label_upper := MaxwellSpeed.Maxwell_shear_label_upper
  Maxwell_shear_label_lower := MaxwellSpeed.Maxwell_shear_label_lower
  Maxwell_shear_wire_upper := MaxwellSpeed.Maxwell_shear_wire_upper
  Maxwell_shear_wire_lower := MaxwellSpeed.Maxwell_shear_wire_lower

theorem RMaxwellSpeedLaw.of_prerequisites [ActionFacts] [MaxwellFacts] [ComparatorFacts] [GradeFacts]
    [DialFacts] [DefectFacts] [TensorFacts] [ComplexFacts] [MaxwellDialLaw] : RMaxwellSpeedLaw where
  RMaxwell_lipschitz := MaxwellSpeed.RMaxwell_lipschitz
  RMaxwell_shear_act_upper := MaxwellSpeed.RMaxwell_shear_act_upper
  RMaxwell_shear_act_lower := MaxwellSpeed.RMaxwell_shear_act_lower

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
