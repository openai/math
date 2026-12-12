module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Projector
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Cayley
import Mathlib.Analysis.Matrix.PosDef

/-!
# The cusp direction lemma

Suppose the rational projector onto D has bounded denominator
`d`. At every reduced point of D sufficiently high in terms of
`d` there is a positive-semidefinite direction along which we can
move slightly *down* in D, lowering height and preserving thickness.

Indeed a short lattice vector gives an even shorter rank-one Lie
element; project it onto D. The projection must act by zero on
any vector of bounded length whose image is integral (up to
denominator). Applying to vertical vectors shows the projection
has pure shear type. Thus its action depends only on horizontal
coordinates; the argument now shows it kills any integral horizontal
vector of bounded Y-length. This lets us find a positive-semidefinite
shear element in D killing these vectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

open Complex (I)

section Determinant

variable {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}

lemma det_one_add_gt (hb : B.PosSemidef) (hne : B ≠ 0) : 1 < (1 + B).det := by
  let u := hb.1.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ _ u
  have hd (X) : (e X).det = X.det := by
    rw [show e X = u.val * X * star u.val from Unitary.conjStarAlgAut_apply ..,
      det_mul, det_mul, mul_right_comm, ← det_mul, u.property.2, det_one, one_mul]
  have he : B = e (diagonal hb.1.eigenvalues) := hb.1.spectral_theorem
  conv_rhs =>
    rw [he, ← map_one e, ← map_add, hd, ← diagonal_one, diagonal_add, det_diagonal]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hb.1.eigenvalues_eq_zero_iff.not.mpr hne)
  conv_lhs => rw [← Finset.prod_const_one (s := Finset.univ (α := n))]
  exact Finset.prod_lt_prod₀ (fun _ _ => one_pos)
    (fun j _ => le_add_of_nonneg_right (hb.eigenvalues_nonneg _))
    ⟨i, Finset.mem_univ _, lt_add_of_pos_right _ (lt_of_le_of_ne (hb.eigenvalues_nonneg i) hi.symm)⟩

lemma det_add_gt (ha : A.PosDef) (hb : B.PosSemidef) (hne : B ≠ 0) :
    A.det < (A+B).det := by
  obtain ⟨F,hF,hA⟩ := pos_factor ha
  have hi := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hF)
  let C := F⁻¹ᵀ * B * F⁻¹
  have he : Fᵀ * C * F = B := by
    unfold C
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hi, transpose_one,
      Matrix.one_mul, Matrix.mul_assoc, hi, Matrix.mul_one]
  have hc : C.PosSemidef := by
    unfold C
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hb.conjTranspose_mul_mul_same _
  have hc' : C ≠ 0 := fun h => hne (by rw [← he, h]; simp)
  have he' : (A+B).det = A.det * (1+C).det := by
    have : A+B = Fᵀ * (1+C) * F := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, he, hA]
    rw [this, hA, det_mul, det_mul, det_mul, mul_right_comm]
  rw [he']
  exact lt_mul_of_one_lt_right ha.det_pos (det_one_add_gt hc hc')

end Determinant

variable {g : ℕ} {τ : Mat g} {D : Loc g}

abbrev RealMat (g : ℕ) := Matrix (Fin g) (Fin g) ℝ

/-- Infinitesimal lower shear. -/
def sh (B : RealMat g) : EndMat g := fromBlocks 0 0 B 0

lemma sh_sq (B : RealMat g) : sh B * sh B = 0 := by
  simp [sh, fromBlocks_multiply]

lemma sh_smul (t : ℝ) (B : RealMat g) : sh (t • B) = t • sh B := by
  simp [sh, fromBlocks_smul]

lemma shear_eq (B : RealMat g) : shear B = 1 + sh B := by
  rw [shear, sh]
  conv_rhs => rw [← fromBlocks_one, fromBlocks_add]
  simp

lemma sandwich_mem {B : RealMat g} (hb : sh B ∈ D.L) {A} (ha : A ∈ D.L) :
    sh B * A * sh B ∈ D.L := by
  have h := D.bracket_closed hb (D.bracket_closed hb ha)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, sh_sq, ← Matrix.mul_assoc,
    Matrix.mul_assoc A, sh_sq, Matrix.mul_zero, Matrix.zero_mul] at h
  convert D.L.smul_mem (-1/2 : ℝ) h using 1
  module

lemma sh_symm {B : RealMat g} (hb : sh B ∈ D.L) : B.IsSymm := by
  have h := D.infSp hb
  simpa [InfSp, Matrix.IsSymm, J, sh, fromBlocks_multiply, fromBlocks_transpose,
    fromBlocks_inj] using h

lemma loc_add_shear (h : τ ∈ loc D) {B : RealMat g} (hb : sh B ∈ D.L) :
    τ + cx B ∈ loc D := by
  refine ⟨h.1.translate (sh_symm hb), ?_⟩
  have hn : sh (-B) = -(sh B) := by simpa using sh_smul (-1) B
  rw [C_translate, shear_eq, shear_eq, hn]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one]
  convert D.L.sub_mem (D.L.add_mem h.2 (D.bracket_closed h.2 hb)) (sandwich_mem hb h.2) using 1
  abel

/-- Move along B by complex z. -/
def move (τ : Mat g) (B : RealMat g) (z : ℂ) := τ + z • cx B

@[simp] lemma move_zero (τ : Mat g) (B) : move τ B 0 = τ := by simp [move]

lemma move_add (τ : Mat g) (B) (z w) : move τ B (z+w) = move (move τ B z) B w := by
  rw [move, add_smul, ← add_assoc]; rfl

lemma analyticAt_move (τ : Mat g) (B) (z) : AnalyticAt ℂ (move τ B) z :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

lemma Y_move (τ : Mat g) (B) (z) : Y (move τ B z) = Y τ + z.im • B := by
  ext; simp [Y_apply, move, cx]

variable {B : RealMat g}

lemma IsSiegel.move_up (h : IsSiegel τ) (hb : B.PosSemidef) {z : ℂ} (hz : 0 ≤ z.im) :
    IsSiegel (move τ B z) :=
  ⟨h.1.add (((isHermitian_iff_isSymm.mp hb.1).map _).smul _),
    by rw [Y_move]; exact h.2.add_posSemidef (hb.smul hz)⟩

lemma loc_move_real (h : τ ∈ loc D) (hb : sh B ∈ D.L) (t : ℝ) :
    move τ B t ∈ loc D := by
  rw [move, Complex.coe_smul, ← cx_smul]
  exact loc_add_shear h (by rw [sh_smul]; exact D.L.smul_mem _ hb)

open Filter Topology

lemma loc_move_near (h : τ ∈ loc D) (hb : sh B ∈ D.L) :
    ∀ᶠ z in 𝓝 (0 : ℂ), move τ B z ∈ loc D := by
  apply analytic_loc (analyticAt_move _ _ 0) (by simpa)
  intro hn
  have ht : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨x,hx,hx'⟩ := ((ht.eventually (eventually_nhdsWithin_iff.mp hn)).and
    self_mem_nhdsWithin).exists
  exact hx (by simpa using hx') (loc_move_real h hb x)

lemma descend (h : τ ∈ loc D) (hth : Thick τ) (hb : sh B ∈ D.L)
    (hp : B.PosSemidef) (hn : B ≠ 0)
    (hk : ∀ x, qv (Y τ) (iv ℝ x) ≤ 1 → B *ᵥ iv ℝ x = 0) :
    ∃ τ' ∈ loc D, ht τ' < ht τ ∧ Thick τ' ∧
      ∃ z : ℂ, 0 ≤ z.im ∧ τ = move τ' B z := by
  have hu : Tendsto (fun t : ℝ => -(t * I)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => -(t * I)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hu' : Tendsto (fun t : ℝ => -(t * I) + -(t * I)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using hu.add hu
  have hh := loc_move_near h hb
  obtain ⟨t,⟨h₁,h₂⟩,ht⟩ :=
    (((hu.eventually hh).and (hu'.eventually hh)).and self_mem_nhdsWithin).exists
  change 0 < t at ht
  refine ⟨_, h₁, ?_, ?_, t * I, by simpa using ht.le, by rw [← move_add, neg_add_cancel, move_zero]⟩
  · have hd := det_add_gt h₁.1.2 (hp.smul ht.le) (smul_ne_zero ht.ne' hn)
    simpa [Siegel.ht, Y_move] using hd
  intro x hx
  rcases le_total (qv (Y τ) (iv ℝ x)) 1 with hx' | hx'
  · rw [Y_move, qv, add_mulVec, smul_mulVec, hk x hx', smul_zero, add_zero]
    exact hth x hx
  · have hq := qv_nonneg h₂.1.2.posSemidef (iv ℝ x)
    simp only [Y_move, Complex.add_im, qv, add_mulVec, add_smul, dotProduct_add] at hq hx' ⊢
    linarith

private lemma projected_short (h : τ ∈ loc D) {d : ℕ} (hd : D.ProjDen d)
    {v : Idx g → ℤ} (hv : v ≠ 0) :
    ∃ N, ix ℝ N ∈ D.L ∧ ix ℝ N ≠ 0 ∧
      hs (H τ) (ix ℝ N) ≤ (d : ℝ)^2 * qv (H τ) (iv ℝ v) ^ 2 := by
  obtain ⟨N,hN⟩ := hd.2 (vecMulVec v v * J (Fin g) ℤ)
  let A := vecMulVec (iv ℝ v) (iv ℝ v) * J (Fin g) ℝ
  rw [ix_mul, ix_J,
    show ix ℝ (vecMulVec v v) = vecMulVec (iv ℝ v) (iv ℝ v) by ext; simp [ix_apply,iv,vecMulVec]] at hN
  have hn : D.proj A ≠ 0 := by
    intro he
    have ht := Loc.trace_proj h A h.2
    rw [he, Matrix.mul_zero, trace_zero, trace_mul_comm] at ht
    unfold A at ht
    rw [Matrix.mul_assoc, vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec] at ht
    exact (qv_iv_pos h.1.H_pos hv).ne ht
  use N
  rw [← hN, hs_smul, ← h.1.hs_rank_J]
  exact ⟨D.L.smul_mem _ (Loc.proj_mem h A), smul_ne_zero (by exact_mod_cast hd.1) hn,
    mul_le_mul_of_nonneg_left (Loc.hs_proj h A) (sq_nonneg _)⟩

variable [BasisBounds.{0}]

private lemma short_map (g d : ℕ) (hd : d ≠ 0) :
    ∃ b : ℝ, ∀ D : Loc g, D.ProjDen d → ∀ τ ∈ loc D, Reduced τ → b < ht τ →
      ∃ N, ix ℝ N ∈ D.L ∧ ix ℝ N ≠ 0 ∧
        ∀ w y, qv (H τ) w ≤ redBound g → ix ℝ N *ᵥ w = iv ℝ y → ix ℝ N *ᵥ w = 0 := by
  have hr := zero_lt_one.trans_le (one_le_redBound g)
  have hp : (0 : ℝ) < (d : ℝ)^2 * redBound g := by positivity
  obtain ⟨b,hb⟩ := short_cusp (g := g) (one_div_pos.mpr hp)
  refine ⟨b,fun D hd' τ h r hh => ?_⟩
  obtain ⟨v,hv,hlt,hm⟩ := hb τ r hh
  obtain ⟨N,hmN,hn,hN⟩ := projected_short h hd' hv
  refine ⟨N,hmN,hn,fun w y hw he => ?_⟩
  let t := qv (H τ) (iv ℝ v)
  have hq : qv (H τ) (iv ℝ y) < t := calc
    _ ≤ hs (H τ) (ix ℝ N) * qv (H τ) w := he ▸ qv_mul_le h.1.H_pos _ _
    _ ≤ ((d : ℝ)^2 * t^2) * redBound g :=
      mul_le_mul hN hw (qv_nonneg h.1.H_pos.posSemidef w) (by positivity)
    _ = (t * ((d : ℝ)^2 * redBound g)) * t := by ring
    _ < t := mul_lt_of_lt_one_left (qv_iv_pos h.1.H_pos hv) ((lt_div_iff₀ hp).mp hlt)
  have hy : y = 0 := by_contra fun hn => hq.not_ge (hm y hn)
  rw [he, hy, iv_zero]

omit [BasisBounds] in
lemma InfSp.shear_of_vertical {A : EndMat g} (ha : InfSp A)
    (hk : ∀ i, A *ᵥ Sum.elim 0 (Pi.single i 1) = 0) :
    ∃ B, A = sh B := by
  rw [← fromBlocks_toBlocks A] at ha hk ⊢
  have h12 : A.toBlocks₁₂ = 0 := by
    ext i j
    have := congrFun (hk j) (.inl i)
    simpa only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add,
      mulVec_single_one] using! this
  have h22 : A.toBlocks₂₂ = 0 := by
    ext i j
    have := congrFun (hk j) (.inr i)
    simpa only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add,
      mulVec_single_one] using! this
  simp [InfSp, Matrix.IsSymm, J, fromBlocks_multiply, fromBlocks_transpose, fromBlocks_inj,
    h12, h22] at ha
  rw [ha.2.1,h12,h22]
  exact ⟨_, rfl⟩

omit [BasisBounds] in
lemma sh_mulVec (B : RealMat g) (x y) :
    sh B *ᵥ Sum.elim x y = Sum.elim (0 : Fin g → ℝ) (B *ᵥ x) := by simp [sh, fromBlocks_mulVec]

private lemma short_shear (g d : ℕ) (hd : d ≠ 0) :
    ∃ b : ℝ, ∀ D : Loc g, D.ProjDen d → ∀ τ ∈ loc D, Reduced τ → b < ht τ →
      ∃ B, sh B ∈ D.L ∧ B ≠ 0 ∧
        ∀ x, qv (Y τ) (iv ℝ x) ≤ 1 → B *ᵥ iv ℝ x = 0 := by
  obtain ⟨b,hb⟩ := short_map g d hd
  refine ⟨b,fun D hd' τ h r hh => ?_⟩
  obtain ⟨N,hm,hn,hk⟩ := hb D hd' τ h r hh
  have hv (i) : ix ℝ N *ᵥ Sum.elim 0 (Pi.single i 1) = 0 := by
    apply hk _ (N *ᵥ Sum.elim 0 (Pi.single i 1))
    · rw [h.1.qv_vertical, qv_single, one_pow, one_mul]
      exact (le_abs_self _).trans
        ((Y τ)⁻¹.norm_entry_le_entrywise_sup_norm.trans r.invBound)
    · rw [iv_mulVec, iv_elim, iv_zero, iv_single, Int.cast_one]
  obtain ⟨B,he⟩ := (D.infSp hm).shear_of_vertical hv
  refine ⟨B, he ▸ hm, fun hz => hn (by rw [he,hz]; simp [sh]), fun x hx => ?_⟩
  have hz : ix ℝ N *ᵥ Sum.elim (iv ℝ x) (-(X τ *ᵥ iv ℝ x)) = 0 := by
    apply hk _ (N *ᵥ Sum.elim x 0)
    · rw [h.1.qv_H, add_neg_cancel, qv_zero, add_zero]
      exact hx.trans (one_le_redBound g)
    · rw [iv_mulVec, iv_elim, he, sh_mulVec, sh_mulVec]
  rw [he, sh_mulVec] at hz
  exact congrArg sndV hz

omit [BasisBounds] in
private lemma gram_ne {G B : RealMat g} (h : G.PosDef) (hb : B ≠ 0) :
    Bᵀ * G * B ≠ 0 := by
  intro he
  have hz (x) : B *ᵥ x = 0 := by
    by_contra hn
    have hp := qv_pos h hn
    rw [← qv_pull, he] at hp
    simp [qv] at hp
  apply hb
  ext i j
  simpa using congrFun (hz (Pi.single j 1)) i

/-- High enough, every reduced point sits in a vertical half-plane
whose boundary is thick and of strictly lower height. -/
theorem cusp_descent (g d : ℕ) (hd : d ≠ 0) :
    ∃ b : ℝ, ∀ D : Loc g, D.ProjDen d → ∀ τ ∈ loc D, Reduced τ → b < ht τ →
      ∃ τ' ∈ loc D, ht τ' < ht τ ∧
        ∃ B : RealMat g, B.PosSemidef ∧
          (∃ z : ℂ, 0 ≤ z.im ∧ τ = move τ' B z) ∧
          ∀ t : ℝ, move τ' B t ∈ loc D ∧ Thick (move τ' B t) ∧ ht (move τ' B t) = ht τ' := by
  obtain ⟨b,hb⟩ := short_shear g d hd
  refine ⟨b,fun D hd' τ h r hh => ?_⟩
  obtain ⟨B,hB,hne,hk⟩ := hb D hd' τ h r hh
  have hm : sh (Bᵀ * (Y τ)⁻¹ * B) ∈ D.L := by
    simpa [C, sh, fromBlocks_multiply, (sh_symm hB).eq] using sandwich_mem hB h.2
  have hp : (Bᵀ * (Y τ)⁻¹ * B).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.1.2.inv.posSemidef.conjTranspose_mul_mul_same _
  obtain ⟨τ',h',hlt,ht,he⟩ := descend h r.thick hm hp (gram_ne h.1.2.inv hne)
    (fun x hx => by rw [← mulVec_mulVec, hk x hx, mulVec_zero])
  exact ⟨τ',h',hlt,_,hp,he,fun t => ⟨loc_move_real h' hm _, by simpa [Thick,Y_move] using ht,
    by simp [Siegel.ht,Y_move]⟩⟩

end OAI.NumberTheory.Transcendence.Exponential.Siegel
