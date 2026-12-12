module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Reduction
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Rational

/-!
# A rational projector

The trace-orthogonal projector onto L has uniformly bounded
denominator under integral conjugation. It also contracts
Hilbert–Schmidt norm at each point of the Lie slice. In particular
only finitely many conjugate slices can meet a compact subset of
Siegel space.

This projector will also be of central importance at cusps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

section HS

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℝ

def hadj (G A : M) : M := G⁻¹ * Aᵀ * G

/-- Squared Hilbert–Schmidt norm. -/
def hs (G A : M) : ℝ := (hadj G A * A).trace

lemma hs_smul (G : M) (a : ℝ) (A : M) : hs G (a • A) = a ^ 2 * hs G A := by
  simp [hs, hadj, sq, mul_assoc]

variable {G : Matrix n n ℝ}

lemma trace_hadj (h : G.PosDef) (A B : M) : (hadj G A * B).trace = (hadj G B * A).trace := by
  have hm := isHermitian_iff_isSymm.mp h.1
  rw [← trace_transpose]
  simp only [hadj, transpose_mul, transpose_transpose, hm.eq, hm.inv.eq]
  conv_rhs => rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma hs_sub (h : G.PosDef) (A B : M) :
    hs G (A - B) = hs G A + hs G B - 2 * (hadj G B * A).trace := by
  have : hadj G (A-B) = hadj G A - hadj G B := by simp [hadj, Matrix.mul_sub, Matrix.sub_mul]
  simp only [hs, this, Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_hadj h A B]
  ring

lemma hs_nonneg (h : G.PosDef) (A : M) : 0 ≤ hs G A := by
  obtain ⟨F,_,hf⟩ := pos_factor h.inv
  simp only [hs, hadj, hf, Matrix.mul_assoc]
  rw [trace_mul_comm]
  have := (h.posSemidef.conjTranspose_mul_mul_same (A * Fᵀ)).trace_nonneg
  simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using this

lemma trace_hadj_rank (h : G.PosDef) (x y) (A : M) :
    (hadj G (vecMulVec y (G *ᵥ x)) * A).trace = y ⬝ᵥ G *ᵥ (A *ᵥ x) := by
  rw [hadj, transpose_vecMulVec, mul_vecMulVec, mulVec_mulVec,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h.isUnit), one_mulVec,
    vecMulVec_mul, vecMulVec_mul, trace_vecMulVec, dotProduct_comm,
    ← dotProduct_mulVec, ← dotProduct_mulVec]

lemma hs_rank (h : G.PosDef) (x y) :
    hs G (vecMulVec y (G *ᵥ x)) = qv G x * qv G y := by
  rw [hs, trace_hadj_rank h, vecMulVec_mulVec, dotProduct_comm _ x,
    op_smul_eq_smul, mulVec_smul, dotProduct_smul]
  rfl

lemma qv_mul_le (h : G.PosDef) (A : M) (x) : qv G (A *ᵥ x) ≤ hs G A * qv G x := by
  by_cases hx : x = 0
  · simp [hx]
  have := hs_nonneg h (qv G x • A - vecMulVec (A *ᵥ x) (G *ᵥ x))
  rw [hs_sub h, hs_smul, hs_rank h, Matrix.mul_smul, trace_smul, trace_hadj_rank h,
    smul_eq_mul, ← qv] at this
  apply le_of_mul_le_mul_left _ (qv_pos h hx)
  linarith

lemma hs_pos (h : G.PosDef) {A : M} (hA : A ≠ 0) : 0 < hs G A := by
  obtain ⟨x,hx⟩ : ∃ x, A *ᵥ x ≠ 0 := by
    by_contra! hall
    apply hA
    ext i j
    simpa using congrFun (hall (Pi.single j 1)) i
  exact pos_of_mul_pos_left ((qv_pos h hx).trans_le (qv_mul_le h A x)) (qv_nonneg h.posSemidef _)

lemma continuousAt_hs {X : Type*} [TopologicalSpace X] {f : X → M} {x}
    (hf : ContinuousAt f x) (hu : IsUnit (f x)) (A : M) :
    ContinuousAt (Function.uncurry (fun x => hs (f x))) (x,A) := by
  have hi : ContinuousAt (Inv.inv ∘ f) x := (continuous_inv_at hu).comp hf
  have hh : ContinuousAt (fun z => f z.1) (x,A) :=
    hf.comp (f := Prod.fst) (x := (x,A)) continuousAt_fst
  have hi' : ContinuousAt (fun z => (f z.1)⁻¹) (x,A) :=
    hi.comp (f := Prod.fst) (x := (x,A)) continuousAt_fst
  unfold Function.uncurry hs hadj
  fun_prop

end HS

variable {g : ℕ} {τ : Mat g} {K : Set (Mat g)}
local notation "V" => EndMat g
local notation "𝓙" => Matrix.J (Fin g) ℝ

lemma continuous_hs (h : IsSiegel τ) (A : V) :
    ContinuousAt (Function.uncurry (fun τ => hs (H τ))) (τ,A) := by
  exact continuousAt_hs h.continuousAt_H h.H_pos.isUnit A

lemma hs_bound (hK : IsCompact K) (hp : ∀ τ ∈ K, IsSiegel τ) (b : ℝ) :
    ∃ c : ℝ, ∀ τ ∈ K, ∀ A : V, hs (H τ) A ≤ b → ‖A‖ ≤ c := by
  obtain ⟨d,hd,h⟩ := quad_lower_bound hK (fun τ => hs (H τ))
    (fun _ h => (continuous_hs (hp _ h.1) _).continuousWithinAt)
    (fun τ h _ => hs_pos (hp τ h).H_pos) (fun _ _ => hs_smul _)
  exact ⟨Real.sqrt (b / d), fun τ hτ A ha =>
    Real.le_sqrt_of_sq_le ((le_div_iff₀' hd).mpr ((h τ hτ A).trans ha))⟩

lemma IsSiegel.inv_H (h : IsSiegel τ) : (H τ)⁻¹ = C τ * 𝓙 := by
  apply inv_eq_right_inv
  rw [H, Matrix.mul_assoc, ← Matrix.mul_assoc (C τ), h.C_sq]
  simp [J_squared]

lemma IsSiegel.hs_rank_J (h : IsSiegel τ) (v) :
    hs (H τ) (vecMulVec v v * 𝓙) = qv (H τ) v ^ 2 := by
  have hc : H τ * C τ = -𝓙 := by rw [H, Matrix.mul_assoc, h.C_sq]; simp
  have he : v ᵥ* 𝓙 = H τ *ᵥ C τ *ᵥ v := by
    rw [mulVec_mulVec, hc, ← mulVec_transpose, J_transpose]
  have hf : (C τ)ᵀ * H τ * C τ = H τ := by
    rw [Matrix.mul_assoc, hc, Matrix.mul_neg, infSp_iff.mp h.infSp, neg_neg]; rfl
  rw [vecMulVec_mul, he, hs_rank h.H_pos, ← qv_pull, hf, sq]

variable {D : Loc g}

/-- Triple product closure with a complex structure. -/
lemma hadj_mem (h : τ ∈ loc D) {A} (ha : A ∈ D.L) : hadj (H τ) A ∈ D.L := by
  have he : hadj (H τ) A = C τ * A * C τ := by
    rw [hadj, h.1.inv_H, H, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ,
      infSp_iff.mp (D.infSp ha), Matrix.mul_assoc (C τ), Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc 𝓙, ← Matrix.mul_assoc 𝓙, J_squared]
    simp [Matrix.mul_assoc]
  rw [he]
  have hm := D.bracket_closed h.2 (D.bracket_closed h.2 ha)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, h.1.C_sq,
    ← Matrix.mul_assoc, Matrix.mul_assoc A, h.1.C_sq] at hm
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one] at hm
  convert D.L.sub_mem (D.L.smul_mem (-1/2 : ℝ) hm) ha using 1
  module

namespace Loc

open Module

def tr (D : Loc g) : V →ₗ[ℝ] Dual ℝ D.L where
  toFun A := {
    toFun := fun B => (B.val * A).trace
    map_add' := by simp [Matrix.add_mul]
    map_smul' := by simp
  }
  map_add' := by intros; ext; simp [Matrix.mul_add]
  map_smul' := by intros; ext; simp

private lemma tr_bijective (h : τ ∈ loc D) :
    Function.Bijective (D.tr.comp D.L.subtype) := by
  have hi : Function.Injective (D.tr.comp D.L.subtype) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨A,ha⟩ he
    have hz : hs (H τ) A = 0 := LinearMap.congr_fun he ⟨_, hadj_mem h ha⟩
    exact Subtype.ext (show A = 0 from by_contra fun hn => (hs_pos h.1.H_pos hn).ne' hz)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi⟩

open Classical in
/-- Trace-orthogonal projector (when slice nonempty). -/
def proj (D : Loc g) : V →ₗ[ℝ] V :=
  if h : Function.Bijective (D.tr.comp D.L.subtype) then
    D.L.subtype ∘ₗ (LinearEquiv.ofBijective _ h).symm.toLinearMap ∘ₗ D.tr
  else 0

lemma proj_mem (h : τ ∈ loc D) (A : V) : D.proj A ∈ D.L := by
  rw [proj, dite_eq_left (tr_bijective h)]
  exact (LinearEquiv.ofBijective _ (tr_bijective h) |>.symm (D.tr A)).property

private lemma tr_proj (h : τ ∈ loc D) (A : V) : D.tr (D.proj A) = D.tr A := by
  rw [proj, dite_eq_left (tr_bijective h)]
  exact (LinearEquiv.ofBijective _ (tr_bijective h)).apply_symm_apply _

lemma trace_proj (h : τ ∈ loc D) (A : V) {B} (hB : B ∈ D.L) :
    (B * D.proj A).trace = (B * A).trace :=
  LinearMap.congr_fun (tr_proj h A) ⟨B,hB⟩

lemma proj_eq (h : τ ∈ loc D) (A : V) {B} (hB : B ∈ D.L)
    (he : ∀ X ∈ D.L, (X * B).trace = (X * A).trace) : D.proj A = B := by
  have ht : D.tr B = D.tr A := LinearMap.ext (fun x => he x x.property)
  exact congrArg Subtype.val ((tr_bijective h).1
    (a₁ := ⟨_, proj_mem h A⟩) (a₂ := ⟨B,hB⟩) ((tr_proj h A).trans ht.symm))

lemma proj_range (h : τ ∈ loc D) : LinearMap.range D.proj = D.L := by
  ext A
  exact ⟨by rintro ⟨B,rfl⟩; exact proj_mem h B, fun ha => ⟨A, proj_eq h A ha (by simp)⟩⟩

lemma hs_proj (h : τ ∈ loc D) (A : V) : hs (H τ) (D.proj A) ≤ hs (H τ) A := by
  have hn := hs_nonneg h.1.H_pos (A - D.proj A)
  rw [hs_sub h.1.H_pos, ←trace_proj h A (hadj_mem h (proj_mem h A)), ← hs] at hn
  linarith

lemma proj_ad (h : τ ∈ loc D) (P : Gamma g) (A : V) :
    (P.slice D).proj (P.ad A) = P.ad (D.proj A) := by
  apply proj_eq (P.act_mem h) _ (P.mem_slice.mpr ⟨_, proj_mem h A, rfl⟩)
  intro X hX
  obtain ⟨Y,hY,rfl⟩ := P.mem_slice.mp hX
  rw [← P.ad_mul, ← P.ad_mul, P.trace_ad, P.trace_ad, trace_proj h A hY]

private lemma coeff_trace (φ : Dual ℚ ℝ) (A : V) :
    (coeffMat φ A).trace = (φ A.trace : ℚ) := by
  simp [Matrix.trace, coeffMat_apply]

private lemma proj_rx (h : τ ∈ loc D) (A : Matrix (Idx g) (Idx g) ℚ) :
    ∃ B, D.proj (rx A) = rx B := by
  obtain ⟨φ,hφ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective ℚ ℝ))
  have hbase : coeffMat φ (rx A) = rx A := by
    ext i j
    exact congrArg (algebraMap ℚ ℝ) (LinearMap.congr_fun hφ (A i j))
  use (D.proj (rx A)).map φ
  apply proj_eq h _ (D.definedOver.coeff (proj_mem h (rx A)) φ)
  intro X hX
  rw [← D.rational] at hX
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨hx,X,rfl⟩ := hX
    change (rx X * _).trace = _
    rw [← coeff_rx_mul, coeff_trace, trace_proj h _ hx, ← coeff_trace, coeff_rx_mul, hbase]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [Matrix.add_mul, h₁, h₂]
  | smul _ _ _ hh => simp [hh]

/-- Projector defined with bounded denominator. -/
def ProjDen (D : Loc g) (d : ℕ) : Prop :=
  d ≠ 0 ∧ ∀ A, ∃ B, (d : ℝ) • D.proj (ix ℝ A) = ix ℝ B

lemma exists_projDen (h : τ ∈ loc D) : ∃ d, D.ProjDen d := by
  have hr (i j : Idx g) : ∃ q, D.proj (ix ℝ (single i j 1)) = rx q := by
    rw [show ix ℝ (single i j 1) = rx (single i j 1) by
      ext; simp [ix_apply, rx, single_apply, apply_ite Rat.cast]]
    exact proj_rx h _
  choose q hq using hr
  obtain ⟨d,hd,_,hd'⟩ := clear_den
    (fun p : Idx g × Idx g × Idx g × Idx g => q p.1 p.2.1 p.2.2.1 p.2.2.2)
  choose a ha using hd'
  refine ⟨d,hd,fun A => ?_⟩
  induction A using Matrix.induction_on' with
  | h_zero => exact ⟨0, by simp⟩
  | h_add _ _ h₁ h₂ =>
    obtain ⟨B,hB⟩ := h₁
    obtain ⟨C,hC⟩ := h₂
    exact ⟨B+C, by rw [ix_add, map_add, smul_add, hB, hC, ix_add]⟩
  | h_std_basis i j z =>
    refine ⟨z • of (fun k l => a (i,j,k,l)), ?_⟩
    rw [show single i j z = z • single i j 1 by simp,
      ix_zsmul, map_smul, hq, smul_comm, ix_zsmul]
    congr 1
    ext k l
    simpa [rx, ix_apply] using congrArg (Rat.cast : ℚ → ℝ) (ha (i,j,k,l))

private lemma ix_ad (P : Gamma g) (A : Matrix (Idx g) (Idx g) ℤ) :
    ix ℝ (P.ad A) = P.ad (ix ℝ A) := by
  simp [Gamma.ad_apply, Gamma.mx, ix_mul, show ix ℤ (m := Idx g) (n := Idx g) = id by
    ext; simp [ix_apply]]

lemma ProjDen.slice (h : τ ∈ loc D) {d} (hd : D.ProjDen d) (P : Gamma g) :
    (P.slice D).ProjDen d := by
  refine ⟨hd.1, fun A => ?_⟩
  obtain ⟨B,hB⟩ := hd.2 (P⁻¹.ad A)
  use P.ad B
  rw [ix_ad, ← hB, map_smul, ← proj_ad h, ix_ad, ← Gamma.mul_ad, inv_mul_cancel, Gamma.one_ad]

lemma finite_projDen (hK : IsCompact K) (hp : ∀ τ ∈ K, IsSiegel τ) (d : ℕ) :
    {D : Loc g | D.ProjDen d ∧ (loc D ∩ K).Nonempty}.Finite := by
  let S := {D : Loc g | D.ProjDen d ∧ (loc D ∩ K).Nonempty}
  have hf (A) : ((fun D : Loc g => (d : ℝ) • D.proj (ix ℝ A)) '' S).Finite := by
    obtain ⟨c,_,hc⟩ := compact_bound hK (f := fun τ => hs (H τ) (ix ℝ A)) (fun τ h =>
      ((continuous_hs (hp τ h) _).comp (f := fun τ => (τ,ix ℝ A)) (x := τ)
        (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt)
    obtain ⟨b,hb⟩ := hs_bound hK hp c
    apply ((finite_ix_bound (‖(d : ℝ)‖ * b)).image (ix ℝ)).subset
    rintro _ ⟨D, ⟨hd,τ,h,hτ⟩, rfl⟩
    obtain ⟨B,hB⟩ := hd.2 A
    refine ⟨B, ?_, hB.symm⟩
    rw [Set.mem_ofPred, ← hB, norm_smul]
    exact mul_le_mul_of_nonneg_left (hb τ hτ _ ((hs_proj h _).trans (hc _ hτ))) (norm_nonneg _)
  let f (D : Loc g) (p : Idx g × Idx g) :=
    (d : ℝ) • D.proj (ix ℝ (single p.1 p.2 1))
  refine (Set.Finite.pi' (fun p : Idx g × Idx g => hf (single p.1 p.2 1))).of_injOn
    (f := f) ?_ ?_
  · exact fun D h _ => ⟨D,h,rfl⟩
  rintro D ⟨hd,_,h,_⟩ D' ⟨_,_,h',_⟩ he
  apply Loc.ext
  rw [← proj_range h, ← proj_range h']
  congr 1
  apply LinearMap.ext
  intro A
  induction A using Matrix.induction_on' with
  | h_zero => simp
  | h_add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | h_std_basis i j a =>
    rw [show single i j a = a • ix ℝ (single i j 1) by ext; simp [ix_apply,single_apply],
      map_smul, map_smul]
    congr 1
    exact smul_right_injective _ (show (d : ℝ) ≠ 0 by exact_mod_cast hd.1) (congrFun he (i,j))

end Loc

end OAI.NumberTheory.Transcendence.Exponential.Siegel
