module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.GateSyntax
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ArchimedeanCompatibility
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.SingularValues

/-!
# Gates, SVD and drift

Continuing Tube (same credits; reusing old SVD, normalization, moments,
MatrixIso tools).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL
open Filter Topology
open scoped BigOperators

open Matrix

section

variable {Q R : Type} [Fintype Q] [Fintype R]

lemma center_mean [Nonempty Q] (d : Q → ℝ) : 𝔼 i, center d i = 0 := by
  simp [center, Finset.expect_sub_distrib]

lemma sd_nonneg (d : Q → ℝ) : 0 ≤ sd d := Real.sqrt_nonneg _

lemma sd_sq (d : Q → ℝ) : sd d ^ 2 = 𝔼 i, center d i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)

lemma sd_sq_le [Nonempty Q] (d : Q → ℝ) : sd d ^ 2 ≤ 𝔼 i, d i ^ 2 := by
  rw [sd_sq]
  simp [center, sub_sq, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.expect_mul, ← Finset.mul_expect]
  nlinarith

lemma sd_le [Nonempty Q] (d : Q → ℝ) {C : ℝ} (h : ∀ i, |d i| ≤ C) : sd d ≤ C := by
  refine le_of_sq_le_sq ((sd_sq_le d).trans ?_) ((abs_nonneg _).trans (h (Classical.ofNonempty)))
  exact Finset.expect_le Finset.univ_nonempty fun i _ => sq_le_sq' (abs_le.mp (h i)).1 (abs_le.mp (h i)).2

lemma sd_equiv (e : Q ≃ R) {d : Q → ℝ} {c : R → ℝ} (h : ∀ i, d i = c (e i)) :
    sd d = sd c := by
  refine congrArg Real.sqrt (Fintype.expect_equiv e _ _ fun i => ?_)
  rw [center, center, Fintype.expect_equiv e _ _ h, h]

variable [DecidableEq Q] [DecidableEq R]

lemma level_unitary {g : ComplexGL Q} (h : Uni g) : level g = g.val := by simp [level, drone_uni h]

@[simp] lemma level_one : level (1 : ComplexGL Q) = 1 := level_unitary .one

lemma level_mul (g h : ComplexGL Q) : level (g*h) = level g * level h := by
  simp only [level, drone_mul, neg_add_rev, Real.exp_add, Complex.ofReal_mul, Units.val_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]

open scoped Kronecker in
lemma level_kron [Nonempty Q] [Nonempty R] (g : ComplexGL Q) (h : ComplexGL R) :
    level (g.kronecker h) = level g ⊗ₖ level h := by
  ext
  simp [level, drone_kron, neg_add_rev, Real.exp_add, kron_apply]
  ring

lemma level_wire (e : Q ≃ R) (g : ComplexGL Q) :
    level (wire e g) = (level g).submatrix e.symm e.symm := by
  simp only [level, drone_wire]
  rfl

lemma level_normed {g : ComplexGL Q} (h : ‖g.val.det‖ = 1) : level g = g.val := by
  simp [level, drone, h]

lemma det_level [Nonempty Q] (g : ComplexGL Q) : ‖(level g).det‖ = 1 := by
  rw [level, det_smul, norm_mul, norm_pow, Complex.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_nat_mul, drone, mul_neg, mul_div_cancel₀ _ (by positivity),
    Real.exp_neg, Real.exp_log (norm_pos_iff.mpr (ComplexGL.det_ne g))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ComplexGL.det_ne g))

open Spectrum

lemma drone_pitch {g : ComplexGL Q} (s : LogSVD g.val) : drone g = 𝔼 i, s.pitch i := by
  rw [drone, s.log_det, Finset.expect_eq_sum_div_card, Finset.card_univ]

def level_stave {g : ComplexGL Q} (s : LogSVD g.val) : LogSVD (level g) := s.tune (-drone g)

lemma pitch_level {g : ComplexGL Q} (s : LogSVD g.val) :
    (level_stave s).pitch = center s.pitch := by
  funext i
  rw [center, ← drone_pitch s]; rfl

lemma pitches {A : Matrix Q Q ℂ} (s r : LogSVD A) :
    ∃ e : Equiv.Perm Q, ∀ i, s.pitch i = r.pitch (e i) := by
  let P := r.leftᴴ * s.left
  have h : P * keys (s.pitch + s.pitch) = keys (r.pitch + r.pitch) * P := by
    have e := congrArg (fun m => r.leftᴴ * m * s.left) (s.gram.symm.trans r.gram)
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc r.leftᴴ r.left,
      s.mul_left, r.mul_left, Matrix.one_mul, Matrix.mul_one, P] using e
  have k : P.det ≠ 0 := by
    apply det_ne_zero_of_left_inverse (B := s.leftᴴ * r.left)
    simp [P, Matrix.mul_assoc, ← Matrix.mul_assoc r.left r.leftᴴ, r.left_mul]
  rw [det_apply] at k
  obtain ⟨e,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
  refine ⟨e, fun i => ?_⟩
  have hp : P (e i) i ≠ 0 := fun h => he (by
    rw [show (∏ j, P (e j) j) = 0 from Finset.prod_eq_zero (Finset.mem_univ i) h, smul_zero])
  have a := congrArg (fun m => m (e i) i) h
  simp only [keys, mul_diagonal, diagonal_mul, Pi.add_apply] at a
  have b := Real.exp_injective (Complex.ofReal_injective
    (mul_left_cancel₀ hp (a.trans (mul_comm _ _))))
  linarith

lemma sd_pitch {g : ComplexGL Q} (s : LogSVD g.val) : sd (pitch g) = sd s.pitch := by
  obtain ⟨e,h⟩ := pitches (ComplexGL.stave g) s
  exact sd_equiv e h

lemma sd_pitch_real {g u v : ComplexGL Q} (hu : Uni u) (hv : Uni v)
    {d : Q → ℝ} (e : g = u * wave (fun i => d i) * v) :
    sd (pitch g) = sd d :=
  sd_pitch (g := g) ⟨d, u.val, v.val, hu.2, hv.2, by rw [e]; simp [keys]⟩

lemma sd_pitch_complex {g u v : ComplexGL Q} (hu : Uni u) (hv : Uni v)
    {d : Q → ℂ} (e : g = u * wave d * v) :
    sd (pitch g) = sd fun i => (d i).re := by
  apply sd_pitch_real (hu.mul (.wave (f := fun i => d i - (d i).re) (by simp))) hv
  rw [mul_assoc u (wave (fun i => _ - _)), ← wave_add, e]
  rw [show ((fun i => d i - (d i).re) + (fun i => ((d i).re : ℂ))) = d by ext; simp]

lemma sd_pitch_wave (d : Q → ℂ) :
    sd (pitch (wave d)) = sd fun i => (d i).re :=
  sd_pitch_complex .one .one (by rw [one_mul, mul_one])

lemma sd_pitch_blocks (g : Q → ComplexGL R) :
    sd (pitch (block g)) = sd fun i : Q × R => pitch (g i.1) i.2 := by
  apply sd_pitch_real (.block fun x => uni_stageLeft (g x)) (.block fun x => uni_stageRight (g x))
  have h := block_wave (fun x i => (pitch (g x) i : ℂ))
  unfold Function.uncurry at h
  rw [← h, ← map_mul, ← map_mul]
  exact congrArg block (funext fun x => svd (g x))

lemma sd_pitch_kron (g : ComplexGL Q) (h : ComplexGL R) :
    sd (pitch (g.kronecker h)) = sd fun i : Q × R => pitch g i.1 + pitch h i.2 :=
  sd_pitch (g := g.kronecker h) ((ComplexGL.stave g).kron (ComplexGL.stave h))

lemma sd_pitch_wire (e : Q ≃ R) (g : ComplexGL Q) :
    sd (pitch (wire e g)) = sd (pitch g) :=
  (sd_pitch (g := wire e g) ((ComplexGL.stave g).sub e.symm e.symm)).trans (sd_equiv e.symm fun _ => rfl)

lemma level_wave (d : Q → ℂ) :
    level (wave d) = diagonal (fun q => Complex.exp (d q - (𝔼 i, (d i).re))) := by
  rw [level, drone_wave, wave_val]
  ext q q'
  by_cases h : q = q'
  · subst q'; simp [sub_eq_add_neg, Complex.exp_add, mul_comm]
  · simp [h]

end

variable {ι : Type} {b : ChargeScale ι} {X Y : Safe b.arch}
  {g h : Tube X} {k : Tube Y}

lemma BoundedSurj.mat (hg : BoundedSurj g) (i : ι) : (glide g).mat i = level (g i) := by
  rw [glide, dite_eq_left hg]; exact hg.choose_spec i

lemma certify {d : X ⇝ X} (h : ∀ i, d.mat i = level (g i)) :
    BoundedSurj g ∧ glide g = d := by
  have hg : BoundedSurj g := ⟨_, h⟩
  exact ⟨hg, AdmissibleGate.ext <| funext fun i => (hg.mat i).trans (h i).symm⟩

lemma floats_uni (h : ∀ i, Uni (g i)) : BoundedSurj g :=
  ⟨AdmissibleGate.ofDoor <| MatrixIso.unitary X.post (fun i => (g i).val) (fun i => (h i).2),
    fun i => (level_unitary (h i)).symm⟩

lemma BoundedSurj.one : BoundedSurj (1 : Tube X) := floats_uni fun _ => .one

@[simp] lemma glide_one : glide (1 : Tube X) = idG := (certify (by simp)).2

lemma certify_mul (a : BoundedSurj g) (b : BoundedSurj h) :
    BoundedSurj (g*h) ∧ glide (g*h) = glide h ⨟ glide g :=
  certify fun i => by rw [AdmissibleGate.mat_seq, a.mat, b.mat, Pi.mul_apply, level_mul]

lemma BoundedSurj.mul (a : BoundedSurj g) (b : BoundedSurj h) : BoundedSurj (g*h) := (certify_mul a b).1

lemma glide_mul (a : BoundedSurj g) (b : BoundedSurj h) : glide (g*h) = glide h ⨟ glide g := (certify_mul a b).2

lemma certify_inv (a : BoundedSurj g) :
    BoundedSurj (g⁻¹) ∧ glide g⁻¹ = invG (glide g) :=
  certify fun i => left_inv_eq_right_inv ((glide g).backward i) (by
    rw [a.mat, Pi.inv_apply, ← level_mul, mul_inv_cancel, level_one])

lemma BoundedSurj.inv (a : BoundedSurj g) : BoundedSurj (g⁻¹) := (certify_inv a).1

lemma glide_inv (a : BoundedSurj g) : glide g⁻¹ = invG (glide g) := (certify_inv a).2

lemma certify_par (a : BoundedSurj g) (c : BoundedSurj k) :
    BoundedSurj (g.par k) ∧ glide (g.par k) = glide g ⨷ glide k :=
  certify fun i => by rw [AdmissibleGate.mat_par, a.mat, c.mat]; exact (level_kron ..).symm

lemma BoundedSurj.par (a : BoundedSurj g) (c : BoundedSurj k) : BoundedSurj (g.par k) := (certify_par a c).1

lemma glide_par (a : BoundedSurj g) (c : BoundedSurj k) : glide (g.par k) = glide g ⨷ glide k :=
  (certify_par a c).2

section wire
variable (e : ∀ i, X i ≃ Y i)

lemma certify_wire (a : BoundedSurj g) :
    BoundedSurj (Tube.rewire e g) ∧ glide (Tube.rewire e g) =
      AdmissibleGate.perm (fun i => (e i).symm) ⨟ glide g ⨟ AdmissibleGate.perm e :=
  certify fun i => by
    simp only [Tube.rewire, a.mat, level_wire,
      Equiv.mul_pmat, Equiv.pmat_mul]
    rfl

lemma BoundedSurj.wire (a : BoundedSurj g) : BoundedSurj (Tube.rewire e g) := (certify_wire e a).1

lemma glide_wire (a : BoundedSurj g) : glide (Tube.rewire e g) =
    AdmissibleGate.perm (fun i => (e i).symm) ⨟ glide g ⨟ AdmissibleGate.perm e := (certify_wire e a).2

end wire

lemma glide_perm (e : ∀ i, Equiv.Perm (X i)) :
    glide (X := X) (fun i => perm (e i)) = AdmissibleGate.perm e :=
  (certify fun i => by
    rw [AdmissibleGate.mat_perm, level_unitary (.perm _)]
    ext a b; rw [perm_apply, Equiv.pmat_apply]; simp [Equiv.symm_apply_eq]).2

open Spectrum

lemma drift_nonneg (g : Tube X) (i : ι) : 0 ≤ drift g i :=
  mul_nonneg (b.t_pos i).le (sd_nonneg _)

lemma drift_sq (g : Tube X) (i : ι) (s : LogSVD (level (g i))) :
    drift g i ^ 2 = 𝔼 j, (b.t i * s.pitch j)^2 := by
  obtain ⟨e,h⟩ := pitches (level_stave (stave (g i))) s
  rw [pitch_level] at h
  rw [drift, mul_pow, sd_sq, Finset.mul_expect]
  exact Fintype.expect_equiv e _ _ fun j => by rw [mul_pow, ← h]; rfl

lemma light_of_tendsto {p : ℝ} (h : Tendsto (drift g) b.U (𝓝 p)) : Light g :=
  ⟨_, h.eventually (ge_mem_nhds (lt_add_one p))⟩

lemma Light.tendsto (h : Light g) : Tendsto (drift g) b.U (𝓝 (peak g)) := by
  obtain ⟨C,h⟩ := h
  have hs : Set.Icc 0 C ∈ b.U.map (drift g) :=
    h.mono fun i hi => ⟨drift_nonneg _ _, hi⟩
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hs
  change Tendsto (drift g) b.U (𝓝 x) at hx
  rwa [peak, hx.limUnder_eq]

lemma Light.peak_nonneg (h : Light g) : 0 ≤ peak g :=
  ge_of_tendsto' h.tendsto (drift_nonneg g)

lemma Light.admissible (h : Light g) (s : ∀ i, LogSVD (level (g i))) :
    MatrixIso.Admissible b.U X.toFrame (fun i j => b.t i * (s i).pitch j) := by
  refine MatrixIso.Admissible.of_det X.post (fun i => level (g i)) s
    (by simp [det_level]) ?_
  obtain ⟨C,h⟩ := h
  exact ⟨C^2, h.mono fun i hi => (drift_sq _ _ (s i)).symm.trans_le
    (pow_le_pow_left₀ (drift_nonneg _ _) hi _)⟩

lemma Light.floats (h : Light g) : BoundedSurj g :=
  ⟨AdmissibleGate.ofDoor (MatrixIso.ofStave X.post _ (fun i => level_stave (stave (g i))) (h.admissible _)),
    fun _ => rfl⟩

lemma drift_bend (p : ∀ i, X i → ℂ) (i : ι) :
    drift (bend p) i = b.t i * sd fun j => (p i j).re := by
  rw [drift, bend, sd_pitch_wave]

lemma drift_blocks (g : ∀ i, X i → ComplexGL (Y i)) (i : ι) :
    drift (Tube.blocks g) i =
      b.t i * sd fun j : X i × Y i => pitch (g i j.1) j.2 := by
  rw [drift, Tube.blocks, sd_pitch_blocks]

lemma drift_wire (e : ∀ i, X i ≃ Y i) (g : Tube X) :
    drift (Tube.rewire e g) = drift g := by
  funext; rw [drift, drift, Tube.rewire, sd_pitch_wire]

section page
variable {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R]
  [Nonempty Q] [Nonempty R] {F : ThermalInput} {n : ℕ}

lemma spread_entry {i : F.ι} (g : Site F n i → ComplexGL Q) (x y) :
    (spread F n i g).val x y = ∏ j, (g j).val (x j) (y j) := rfl

lemma uni_spread {i : F.ι} {g : Site F n i → ComplexGL Q} (h : ∀ j, Uni (g j)) :
    Uni (spread F n i g) := by
  rw [uni_iff, ← map_inv]; ext
  rw [conjTranspose_apply, spread_entry, spread_entry, star_prod]
  exact Finset.prod_congr rfl (fun j _ => by rw [Pi.inv_apply, uni_iff.mp (h j)]; rfl)

lemma spread_wave {i : F.ι} (d : Site F n i → Q → ℂ) :
    spread F n i (fun j => wave (d j)) = wave (fun x => ∑ j, d j (x j)) := by
  ext x y
  rw [spread_entry]
  simp [diagonal_apply, Fintype.prod_ite_zero, Complex.exp_sum]
  by_cases h : x = y
  · simp [h]
  · rw [ite_eq_right (fun e => h (funext e)), ite_eq_right h]

lemma spread_perm {i : F.ι} (e : Equiv.Perm Q) :
    spread F n i (fun _ => perm e) = perm (rowMap _ e i) := by
  ext x y
  rw [spread_entry, perm_apply]
  simp_rw [perm_apply, Fintype.prod_ite_zero, Finset.prod_const_one]
  congr! 1
  exact (funext_iff (f := x) (g := rowMap _ e i y)).symm

variable (F n)

lemma spread_wire (i : F.ι) (e : Q ≃ R) (g : Site F n i → ComplexGL Q) :
    spread F n i (fun j => wire e (g j)) =
      wire (rowMap _ e i) (spread F n i g) := by
  ext
  rw [wire_apply, spread_entry, spread_entry]
  rfl

lemma spread_kron (i : F.ι) (g : Site F n i → ComplexGL Q) (h : Site F n i → ComplexGL R) :
    spread F n i (fun j => (g j).kronecker (h j)) =
      wire (rowZip _ Q R i) ((spread F n i g).kronecker (spread F n i h)) := by
  ext
  rw [wire_apply, spread_entry, kron_apply, spread_entry, spread_entry, ← Finset.prod_mul_distrib]
  rfl

lemma spread_block (i : F.ι) (g : Site F n i → Q → ComplexGL R) :
    spread F n i (fun j => block (g j)) =
      wire (rowZip _ Q R i) (block fun x => spread F n i (fun j => g j (x j))) := by
  ext x y
  rw [wire_apply, spread_entry, block_apply, spread_entry]
  simp_rw [block_apply, Fintype.prod_ite_zero]
  congr! 1
  exact ⟨funext, fun h j => congrArg (fun z : F.page n Q i => z j) h⟩

lemma spread_next (i : F.ι) (g : ComplexGL Q) :
    spread F (n+1) i (fun _ => g) =
      wire (pageNext _ n Q i)
        ((spread F n i (fun _ => g)).kronecker (spread F n i (fun _ => g))) := by
  ext
  rw [wire_apply, spread_entry, kron_apply, spread_entry, spread_entry,
    ← (pageDouble F.B n i).prod_comp, Fintype.prod_sum_type]
  rfl

lemma wind_apply (g : F.ι → ComplexGL Q) (i : F.ι) :
    wind F n g i = spread F n i (fun _ => g i) := rfl

lemma drift_wind_raw (g : F.ι → ComplexGL Q) (i : F.ι) :
    drift (wind F n g) i = F.b.t i *
      sd (fun x : F.page n Q i => ∑ j, pitch (g i) (x j)) := by
  rw [drift, wind_apply]
  congr 1
  refine sd_pitch_real
    (uni_spread fun _ => uni_stageLeft (g i)) (uni_spread fun _ => uni_stageRight (g i)) ?_
  simp_rw [Complex.ofReal_sum]
  rw [← spread_wave (fun _ x => (pitch (g i) x : ℂ)), ← map_mul, ← map_mul]
  apply congrArg
  funext; exact svd (g i)

section
omit [DecidableEq Q]
open MatrixAction.Replicas

lemma center_sum (m : ℕ) (d : Q → ℝ) (x : Fin m → Q) :
    center (sum d) x = sum (center d) x := by
  rw [center, mean]
  simp [sum, center, Finset.sum_sub_distrib]

lemma sd_sum (m : ℕ) (d : Q → ℝ) :
    sd (sum (n := m) d) = √(m : ℝ) * sd d := by
  unfold sd
  simp_rw [center_sum]
  rw [second (center_mean d), Real.sqrt_mul (by positivity)]

lemma page_moment (d : Q → ℝ) (i : F.ι) (p : ℝ → ℝ) :
    (𝔼 x, p (center (fun y : F.page n Q i => ∑ j, d (y j)) x)) =
      𝔼 x : Site F n i → Q, p (sum (center d) x) := by
  let e : F.page n Q i ≃ (Site F n i → Q) := Equiv.refl _
  refine Fintype.expect_equiv e _ _ (fun x => ?_)
  rw [← center_sum, center, center, ← Fintype.expect_equiv e _ (sum d) (fun _ => rfl)]; rfl

end

lemma drift_wind (g : F.ι → ComplexGL Q) (i : F.ι) :
    drift (wind F n g) i = F.b.t i * √(pageLen F.B n i : ℝ) * sd (pitch (g i)) := by
  rw [drift_wind_raw, mul_assoc, ← sd_sum]
  congr 1
  exact sd_equiv
    (show F.page n Q i ≃ (Site F n i → Q) from Equiv.refl _) (fun _ => rfl)

lemma step_len (i : F.ι) :
    F.b.step i * √(pageLen F.B n i : ℝ) = √(2 ^ n) := by
  have := F.b_pos i
  rw [F.step, pageLen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.sqrt_mul (by positivity)]
  field_simp

lemma light_wind (g : F.ι → ComplexGL Q)
    (h : ∃ C, ∀ᶠ i in F.b.U, sd (pitch (g i)) ≤ C) :
    Light (wind F n g) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,k⟩ := F.b.bounded
  refine ⟨D * √(2 ^ n) * C, h.mono fun i hi => ?_⟩
  have ht : 0 ≤ D * F.b.step i := (F.b.eps_pos i).le.trans (k i)
  rw [drift_wind, ← step_len F n i, ← mul_assoc D]
  gcongr
  · apply sd_nonneg
  exact (F.b.t_le i).trans (k i)

open scoped Matrix.Norms.L2Operator in
lemma light_wind_compact {g : F.ι → ComplexGL Q} {K : Set (ComplexGL Q)} (hK : IsCompact K)
    (h : ∀ᶠ i in F.b.U, g i ∈ K) : Light (wind F n g) := by
  have ct : Continuous fun x : ComplexGL Q => max ‖x.val‖ ‖(x⁻¹).val‖ := by fun_prop
  obtain ⟨c, hc⟩ := (hK.image ct).bddAbove
  refine light_wind F n g ⟨c, h.mono fun i hi => sd_le _ ?_⟩
  have b := (hc ⟨_, hi, rfl⟩).trans ((lt_add_one c).le.trans (Real.add_one_le_exp c))
  exact abs_pitch_le (max_le_iff.mp b).1 (max_le_iff.mp b).2

lemma floats_wind (g : ComplexGL Q) : BoundedSurj (wind F n fun _ => g) :=
  (light_wind F n _ ⟨_, .of_forall fun _ => le_rfl⟩).floats

lemma ride_mat (g : ComplexGL Q) (i : F.ι) :
    (ride F n g).mat i = level (spread F n i (fun _ => g)) := (floats_wind F n g).mat i

@[simp] lemma ride_one : ride F n (1 : ComplexGL Q) = idG := by
  rw [ride]; exact (congrArg glide (map_one _)).trans glide_one

lemma ride_mul (g h : ComplexGL Q) :
    ride F n (g*h) = ride F n h ⨟ ride F n g :=
  (congrArg glide (map_mul (wind F n) (fun _ => g) (fun _ => h))).trans
    (glide_mul (floats_wind ..) (floats_wind ..))

lemma ride_inv (g : ComplexGL Q) : ride F n g⁻¹ = invG (ride F n g) :=
  (congrArg glide (map_inv (wind F n) (fun _ => g))).trans (glide_inv (floats_wind ..))

lemma ride_perm (e : Equiv.Perm Q) :
    ride F n (perm e) = F.mapG n e := by
  rw [ride, ThermalInput.mapG, ← glide_perm]
  exact congrArg glide (funext fun _ => spread_perm e)

lemma ride_wire (e : Q ≃ R) (g : ComplexGL Q) :
    ride F n (wire e g) =
      F.mapG n e.symm ⨟ ride F n g ⨟ F.mapG n e := by
  apply Eq.trans _ (glide_wire (rowMap _ e) (floats_wind F n g))
  exact congrArg glide (funext fun i => spread_wire F n i _ _)

lemma ride_kron (g : ComplexGL Q) (k : ComplexGL R) :
    ride F n (g.kronecker k) =
      invG (F.zipG n Q R) ⨟ (ride F n g ⨷ ride F n k) ⨟ F.zipG n Q R := by
  unfold ride
  rw [← glide_par (floats_wind ..) (floats_wind ..)]
  apply Eq.trans _ (glide_wire (Y := F.page n (Q × R)) (rowZip _ Q R)
    ((floats_wind F n g).par (floats_wind F n k)))
  exact congrArg glide (funext fun i => spread_kron F n i _ _)

lemma ride_next (g : ComplexGL Q) :
    ride F (n+1) g =
      invG (F.nextG n Q) ⨟ (ride F n g ⨷ ride F n g) ⨟ F.nextG n Q := by
  unfold ride
  rw [← glide_par (floats_wind ..) (floats_wind ..)]
  apply Eq.trans _ (glide_wire (Y := F.page (n+1) Q) (pageNext _ n Q)
    ((floats_wind F n g).par (floats_wind F n g)))
  exact congrArg glide (funext fun i => spread_next F n i _)

lemma send_page (g : F.ι → Q → ComplexGL R) :
    send (X := F.page n Q) F n (fun i x j => g i (x j)) =
      Tube.rewire (fun i => (rowZip _ Q R i).symm) (wind F n fun i => block (g i)) := by
  funext i
  rw [Tube.rewire, wind_apply,
    spread_block F n i (fun _ => g i), ← wire_symm, MulEquiv.symm_apply_apply]
  rfl

lemma send_ride (g : Q → ComplexGL R) :
    glide (send (X := F.page n Q) F n (fun _ x j => g (x j))) =
      F.zipG n Q R ⨟ ride F n (block g) ⨟ invG (F.zipG n Q R) := by
  rw [send_page F n (fun _ => g), glide_wire _ (floats_wind ..)]; rfl

end page

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
