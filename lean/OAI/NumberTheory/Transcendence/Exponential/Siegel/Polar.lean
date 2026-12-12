module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.CMAPI
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Linear
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaBasic
import OAI.NumberTheory.Transcendence.Exponential.CM.PosDef
import OAI.NumberTheory.Transcendence.Exponential.CM.Basis
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Darboux

/-!
# Polar spectral frames

A basis of complexified homology which is orthogonal for
the skew-Hermitian form associated to J, with a prescribed imaginary
eigenvalue (±i) for each basis element. Under conjugation symmetry
and positivity it determines a compatible complex structure.
This gives a formula for a Siegel point as a continuous function
of the spectral data.

For a CM field E and any finite list of CM types, we build such frames
from E-valued vectors at all embeddings, realizing the prescribed
types. Also a rational E-action on homology, specified by its spectrum.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

open Complex (I)
open Module
open scoped ComplexOrder

variable {g : ℕ}

local notation "𝓙" => Matrix.J (Fin g) ℂ

/-- Standard skew-Hermitian pairing. -/
def jp (v w : Idx g → ℂ) : ℂ := star v ⬝ᵥ 𝓙 *ᵥ w

lemma jp_add_left (v w x : Idx g → ℂ) : jp (v+w) x = jp v x + jp w x := by
  simp [jp, add_dotProduct]
lemma jp_add_right (v w x : Idx g → ℂ) : jp v (w+x) = jp v w + jp v x := by
  simp [jp, dotProduct_add, mulVec_add]
lemma jp_smul_left (v w : Idx g → ℂ) (c : ℂ) : jp (c • v) w = star c * jp v w := by
  simp [jp, star_smul, smul_dotProduct]
lemma jp_smul_right (v w : Idx g → ℂ) (c : ℂ) : jp v (c • w) = c * jp v w := by
  simp [jp, mulVec_smul, dotProduct_smul]
lemma jp_swap (v w : Idx g → ℂ) : jp v w = -star (jp w v) := by
  rw [jp, jp, star_dotProduct, star_mulVec, ← dotProduct_mulVec]
  rw [← cx_J, conjTranspose_cx, J_transpose, cx_neg, neg_mulVec, dotProduct_neg, star_neg]

lemma star_mulVec_cx {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (v : n → ℂ) :
    star (cx A *ᵥ v) = cx A *ᵥ star v := by
  rw [star_mulVec, conjTranspose_cx, cx_transpose, vecMul_transpose]

lemma jp_star (v w : Idx g → ℂ) : jp (star v) (star w) = star (jp v w) := by
  unfold jp
  rw [← cx_J, ← star_mulVec_cx]
  simp [dotProduct]

lemma jp_re_zero (v : Idx g → ℂ) : (jp v v).re = 0 := by
  have := congrArg Complex.re (jp_swap v v)
  simp at this
  linarith

lemma jp_positive {v : Idx g → ℂ} (hv : v ≠ 0)
    {A : EndMat g} (hp : (J (Fin g) ℝ * A).PosDef)
    {a : ℂ} (ha : cx A *ᵥ v = a • v) : 0 < a * jp v v := by
  have hp' : (cx (J (Fin g) ℝ * A)).PosDef := (posDef_map_ofReal_iff _).mpr hp
  simpa [cx_mul, cx_J, ← mulVec_mulVec, ha, mulVec_smul, dotProduct_smul, jp]
    using hp'.dotProduct_mulVec_pos hv

variable {ι : Type*} [Fintype ι] {v : ι → Idx g → ℂ} {s : ι → ℂ}

structure Polar (s : ι → ℂ) (v : ι → Idx g → ℂ) : Prop where
  card : Fintype.card ι = Fintype.card (Idx g)
  orth : ∀ ⦃i j⦄, i ≠ j → jp (v i) (v j) = 0
  sign : ∀ i, 0 < (s i * jp (v i) (v i)).re
  wt : ∀ i, s i = I ∨ s i = -I
  conj : ∀ i, ∃ j, v j = star (v i) ∧ s j = star (s i)

lemma Polar.jp_ne (h : Polar s v) (i) : jp (v i) (v i) ≠ 0 := by
  intro he
  simpa [he] using h.sign i

lemma Polar.positive (h : Polar s v) (i) : 0 < s i * jp (v i) (v i) := by
  refine Complex.pos_iff.mpr ⟨h.sign i, ?_⟩
  rcases h.wt i with hi|hi <;> simp [hi, jp_re_zero]

def jpLin (x : Idx g → ℂ) : (Idx g → ℂ) →ₗ[ℂ] ℂ where
  toFun := jp x
  map_add' := jp_add_right x
  map_smul' c y := jp_smul_right x y c

lemma Polar.jp_comb (h : Polar s v) (i) (u : ι → ℂ) :
    jp (v i) (∑ j, u j • v j) = u i * jp (v i) (v i) := by
  change jpLin _ _ = _
  rw [map_sum, Finset.sum_eq_single i]
  · exact jp_smul_right _ _ _
  · intro j _ hj
    rw [map_smul, show jpLin _ _ = 0 from h.orth (Ne.symm hj), smul_zero]
  · simp

lemma Polar.li (h : Polar s v) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro u hu i
  have he := (h.jp_comb i u).symm
  rw [hu, show jp _ 0 = 0 from (jpLin _).map_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (h.jp_ne i)

lemma Polar.span (h : Polar s v) : Submodule.span ℂ (Set.range v) = ⊤ :=
  Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card h.li, finrank_pi, h.card])

def Polar.basis (h : Polar s v) : Basis ι ℂ (Idx g → ℂ) := Basis.mk h.li h.span.ge

lemma Polar.basis_apply (h : Polar s v) (i) : h.basis i = v i := by rw [basis, Basis.coe_mk]

lemma Polar.nonzero (h : Polar s v) (i) : v i ≠ 0 := h.li.ne_zero i

lemma Polar.coeff_eq (h : Polar s v) (x) (i) :
    h.basis.repr x i = jp (v i) x / jp (v i) (v i) := by
  have he := h.basis.sum_repr x
  simp_rw [h.basis_apply] at he
  rw [eq_div_iff (h.jp_ne i), ← h.jp_comb _ (h.basis.repr x), he]

lemma Polar.ext_mat {n : Type*} {A B : Matrix n (Idx g) ℂ} (h : Polar s v)
    (ha : ∀ i, A *ᵥ v i = B *ᵥ v i) : A = B := by
  have he : A.mulVecLin = B.mulVecLin := by
    apply h.basis.ext
    intro i
    rw [h.basis_apply]
    exact ha i
  exact Matrix.ext_of_mulVec_single (fun i => LinearMap.congr_fun he _)

variable {m n α : Type*}

/-- Matrix with the given columns. -/
def colsMat (u : m → n → α) : Matrix n m α := of (fun j i => u i j)

lemma colsMat_apply (u : m → n → α) (i j) : colsMat u i j = u j i := rfl

lemma colsMat_mulVec (u : ι → n → ℂ) (x : ι → ℂ) :
    colsMat u *ᵥ x = ∑ i, x i • u i := by
  ext; simp [mulVec, dotProduct, Finset.sum_apply, colsMat_apply, mul_comm]

omit [Fintype ι] in
lemma colsMat_conj_mulVec_J (v : ι → Idx g → ℂ) (x : Idx g → ℂ) (i) :
    ((colsMat v)ᴴ *ᵥ 𝓙 *ᵥ x) i = jp (v i) x := rfl

/-- Spectral multiplier. -/
def mode (v : ι → Idx g → ℂ) (t : ι → ℂ) :=
  colsMat (fun i => (t i / jp (v i) (v i)) • v i) * (colsMat v)ᴴ * 𝓙

lemma Polar.mode_mulVec (h : Polar s v) (t : ι → ℂ) (i) :
    mode v t *ᵥ v i = t i • v i := by
  rw [mode, ← mulVec_mulVec, ← mulVec_mulVec, colsMat_mulVec,
    Finset.sum_eq_single i]
  · rw [colsMat_conj_mulVec_J, smul_smul, mul_comm,
      div_mul_cancel₀ _ (h.jp_ne i)]
  · intro j _ hj
    rw [colsMat_conj_mulVec_J, h.orth hj, zero_smul]
  · simp

def modeReal (v : ι → Idx g → ℂ) (t : ι → ℂ) : EndMat g :=
  (mode v t).map Complex.re

lemma bar_mulVec (A : Matrix m ι ℂ) (x : ι → ℂ) :
    A.map star *ᵥ star x = star (A *ᵥ x) := by
  ext; simp [mulVec, dotProduct]

lemma Polar.cx_modeReal (h : Polar s v) : cx (modeReal v s) = mode v s := by
  have he : (mode v s).map star = mode v s := by
    apply h.ext_mat
    intro i
    obtain ⟨j, hv, hs⟩ := h.conj i
    rw [h.mode_mulVec, show v i = star (v j) by rw [hv, star_star],
      bar_mulVec, h.mode_mulVec, star_smul, hs, star_star]
  ext i j
  exact Complex.conj_eq_iff_re.mp (congrArg (fun A => A i j) he)

lemma Polar.modeReal_mulVec (h : Polar s v) (i) :
    cx (modeReal v s) *ᵥ v i = s i • v i := by rw [h.cx_modeReal, h.mode_mulVec]

lemma Polar.cols_right_inv (h : Polar s v) :
    ∃ U : Matrix ι (Idx g) ℂ, colsMat v * U = 1 := by
  let e := Pi.basisFun ℂ (Idx g)
  have he : colsMat v = e.toMatrix h.basis := by
    ext; simp [e, colsMat_apply, Basis.toMatrix_apply, h.basis_apply]
  exact ⟨h.basis.toMatrix e, by rw [he, Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]⟩

lemma Polar.pos_of_gram (h : Polar s v) {A : Matrix (Idx g) (Idx g) ℂ}
    (ha : ((colsMat v)ᴴ * A * colsMat v).PosDef) : A.PosDef := by
  obtain ⟨U, hu⟩ := h.cols_right_inv
  have hi : Function.Injective U.mulVec :=
    Function.LeftInverse.injective (g := (colsMat v).mulVec) (fun x => by
      rw [mulVec_mulVec, hu, one_mulVec])
  have hp := ha.conjTranspose_mul_mul_same hi
  rwa [Matrix.mul_assoc, Matrix.mul_assoc _ (colsMat v), hu, Matrix.mul_one,
    ← Matrix.mul_assoc, ← conjTranspose_mul, hu, conjTranspose_one, Matrix.one_mul] at hp

lemma cx_injective : Function.Injective (cx (m := m) (n := n)) :=
  Matrix.map_injective Complex.ofReal_injective

lemma Polar.valid (h : Polar s v) : Valid (modeReal v s) := by
  classical
  constructor
  · apply cx_injective
    apply h.ext_mat
    intro i
    rw [cx_mul, ← mulVec_mulVec, h.modeReal_mulVec, mulVec_smul,
      h.modeReal_mulVec, smul_smul, cx_neg, cx_one]
    rcases h.wt i with hi|hi <;> simp [hi, neg_mulVec]
  · apply (posDef_map_ofReal_iff _).mp
    change (cx (J (Fin g) ℝ * modeReal v s)).PosDef
    rw [cx_mul, cx_J]
    apply h.pos_of_gram
    suffices (colsMat v)ᴴ * (𝓙 * cx (modeReal v s)) * colsMat v =
        diagonal (fun i => s i * jp (v i) (v i)) by
      rw [this, posDef_diagonal_iff]
      exact h.positive
    ext i j
    change (((colsMat v)ᴴ * (𝓙 * cx (modeReal v s))) *ᵥ v j) i = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.modeReal_mulVec, colsMat_conj_mulVec_J,
      jp_smul_right, diagonal_apply]
    split <;> simp_all [h.orth]

def polarPoint (s : ι → ℂ) (v : ι → Idx g → ℂ) : Mat g := ofC (modeReal v s)

lemma Polar.isSiegel (h : Polar s v) : IsSiegel (polarPoint s v) := h.valid.ofC_siegel

lemma Polar.pure (h : Polar s v) (i) :
    cx (C (polarPoint s v)) *ᵥ v i = s i • v i := by
  rw [polarPoint, h.valid.C_ofC, h.modeReal_mulVec]

lemma Polar.eq (h : Polar s v) {τ} (ht : IsSiegel τ)
    (ha : ∀ i, cx (C τ) *ᵥ v i = s i • v i) : polarPoint s v = τ :=
  h.isSiegel.inj ht (cx_injective (h.ext_mat (fun i => (h.pure i).trans (ha i).symm)))

section Continuous

variable {T : Type*} [TopologicalSpace T] {t : T}

omit [Fintype ι] in
lemma continuous_colsMat : Continuous (colsMat (m := ι) (n := n) (α := ℂ)) :=
  continuous_id.matrixOf.matrix_transpose

lemma continuousAt_jp {u w : T → Idx g → ℂ} (hu : ContinuousAt u t) (hw : ContinuousAt w t) :
    ContinuousAt (fun x => jp (u x) (w x)) t := by
  unfold jp
  fun_prop

end Continuous

lemma Polar.continuousAt (h : Polar s v) : ContinuousAt (polarPoint s) v := by
  let f := fun p : (ι → Idx g → ℂ) × (ι → Idx g → ℂ) =>
    (colsMat p.1 * (colsMat p.2)ᴴ * 𝓙).map Complex.re
  let w := fun (x : ι → Idx g → ℂ) i => (s i / jp (x i) (x i)) • x i
  have hf : Continuous f :=
    ((((continuous_colsMat.comp continuous_fst).matrix_mul
      (continuous_colsMat.comp continuous_snd).matrix_conjTranspose).matrix_mul
      continuous_const).matrix_map Complex.continuous_re)
  have hw : ContinuousAt w v := by
    rw [continuousAt_pi]
    intro i
    have hi : ContinuousAt (fun x => x i) v := (continuous_apply i).continuousAt
    exact (continuousAt_const.div (continuousAt_jp hi hi) (h.jp_ne i)).smul hi
  have hm : ContinuousAt (fun x => modeReal x s) v :=
    ContinuousAt.comp (f := fun x => (w x, x)) (g := f) hf.continuousAt (hw.prodMk_nhds continuousAt_id)
  exact ContinuousAt.comp (f := fun x => modeReal x s) (g := ofC) h.valid.analyticAt_ofC.continuousAt hm

/-! ## CM frames -/

open NumberField
open scoped Classical

variable {E : Type} [Field E] [NumberField E]

lemma approx_embeddings {x : (E →+* ℂ) → ℂ}
    (hx : ∀ σ, x (star σ) = star (x σ)) :
    x ∈ closure (Set.range (fun (a : E) (σ : E →+* ℂ) => σ a)) := by
  let b := Module.finBasis ℚ E
  let z := ∑ σ, x σ • (σ ∘ b.traceDual)
  have hstar : star z = z := by
    rw [show star z = ∑ σ, x (star σ) • (star σ ∘ b.traceDual) by
      simp only [z, star_sum, star_smul, hx]; rfl]
    exact Equiv.sum_comp (Equiv.Perm.star : Equiv.Perm (E →+* ℂ)) (fun σ => x σ • (σ ∘ b.traceDual))
  have he (σ : E →+* ℂ) : z ⬝ᵥ (σ ∘ b) = x σ := by
    simp [z, sum_dotProduct, smul_dotProduct, dotProduct_embeddings_traceDual]

  let f := fun (u : Fin (finrank ℚ E) → ℝ) (σ : E →+* ℂ) =>
    ∑ i, (u i : ℂ) * σ (b i)
  have hf : Continuous f := by unfold f; fun_prop
  have hz (i) : ((z i).re : ℂ) = z i := Complex.conj_eq_iff_re.mp (congrFun hstar i)
  rw [show x = f (fun i => (z i).re) from funext (fun σ => by simpa [f, hz, dotProduct] using (he σ).symm)]
  apply map_mem_closure hf ((DenseRange.piMap (fun _ => Rat.denseRange_cast)) _)
  rintro _ ⟨q, rfl⟩
  exact ⟨∑ i, q i • b i, funext fun σ => by simp [f, Rat.smul_def, Pi.map]⟩

open Filter Topology
open NumberField.IsCMField

lemma exists_phase_sign [IsCMField E] (p : CMType E) :
    ∃ a : E, ∀ σ : E →+* ℂ,
      star (σ a) = -σ a ∧ 0 < (p.weight σ * σ a).re := by
  have hx := approx_embeddings (x := fun σ => -p.weight σ) (by simp)
  have he : ∀ᶠ x in 𝓝 (fun σ => -p.weight σ),
      ∀ σ, 0 < (p.weight σ * (x σ - star (x σ))).re := by
    rw [eventually_all]
    intro σ
    apply (isOpen_lt continuous_const (by fun_prop)).mem_nhds
    simp [mul_sub]
    unfold CMType.weight
    split <;> simp
  obtain ⟨-, hh, a, rfl⟩ := mem_closure_iff_nhds.mp hx _ he
  refine ⟨a - complexConj E a, fun σ => ?_⟩
  rw [map_sub, complexEmbedding_complexConj]
  exact ⟨by simp, hh σ⟩

abbrev Slots (ι E : Type*) [Field E] := ι × (E →+* ℂ)

omit [NumberField E] [Fintype ι] in
def embCols (u : ι → n → E) : Slots ι E → n → ℂ :=
  fun s => s.2 ∘ u s.1

omit [NumberField E] [Fintype ι] in
def weights (p : ι → CMType E) : Slots ι E → ℂ := fun s => (p s.1).weight s.2

abbrev PolarCM (p : ι → CMType E) (u : ι → Idx g → E) :=
  Polar (weights p) (embCols u)

abbrev pointCM (p : ι → CMType E) (u : ι → Idx g → E) :=
  polarPoint (weights p) (embCols u)

variable {p : ι → CMType E} {u : ι → Idx g → E}

lemma polar_cm (hcard : Fintype.card (Slots ι E) = Fintype.card (Idx g))
    (ho : ∀ i j, i ≠ j → jp (embCols u i) (embCols u j) = 0)
    (hs : ∀ i, 0 < (weights p i * jp (embCols u i) (embCols u i)).re) :
    PolarCM p u where
  card := hcard
  orth := fun _ _ => ho _ _
  sign := hs
  wt := by intro; unfold weights CMType.weight; split <;> simp
  conj := fun (i, σ) => ⟨(i, star σ), rfl, by simp [weights]⟩

lemma PolarCM.pure_type (h : PolarCM p u) (i) :
    (p i).Pure (C (pointCM p u)) (u i) :=
  fun σ => h.pure (i, σ)

lemma PolarCM.isCM (h : PolarCM p u) : IsCM (pointCM p u) E :=
  top_unique (h.span.ge.trans (Submodule.span_mono (by
    rintro _ ⟨⟨i, σ⟩, rfl⟩
    exact ⟨p i, u i, σ, h.pure_type i, rfl⟩)))


variable [IsCMField E]

/-- Rectangular product over all embeddings gives rational entries. -/
lemma trace_product (v : ι → m → E) (w : ι → n → E) (a : ι → E) :
    ∃ q : Matrix m n ℚ,
      colsMat (embCols v) * diagonal (fun s : Slots ι E => s.2 (a s.1)) *
      (colsMat (embCols w))ᴴ = q.map Rat.cast := by
  refine ⟨of (fun i j => ∑ k,
    Algebra.trace ℚ E (v k i * a k * complexConj E (w k j))), ?_⟩
  ext i j
  rw [mul_apply, Fintype.sum_prod_type]
  simp [← sum_embeddings, colsMat_apply, embCols]

private lemma exists_dual_cols (ι : Type*) (E : Type) [Fintype ι] [Field E] [NumberField E] [IsCMField E] :
    ∃ v w : ι → Slots ι E → E, (colsMat (embCols w))ᴴ * colsMat (embCols v) = 1 := by
  let b := (finBasis ℚ E).reindex (Fintype.equivFinOfCardEq (Embeddings.card E ℂ)).symm
  refine ⟨fun i (j, σ) => if i = j then b σ else 0,
    fun i (j, σ) => if i = j then complexConj E (b.traceDual σ) else 0, ?_⟩
  ext ⟨i, σ⟩ ⟨j, τ⟩
  rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · by_cases h : j = i
    · subst j
      simpa [colsMat_apply, embCols, one_apply, dotProduct, eq_comm] using
        dotProduct_embeddings_traceDual b σ τ
    · simp [colsMat_apply, embCols, h, one_apply, Ne.symm h]
  · intro k _ hk
    simp [colsMat_apply, embCols, Ne.symm hk]
  · simp

abbrev cq (q : Matrix m n ℚ) : Matrix m n ℂ := q.map Rat.cast

lemma cq_mul {l : Type*} [Fintype n] (q : Matrix m n ℚ) (r : Matrix n l ℚ) :
    cq (q * r) = cq q * cq r := Matrix.map_mul (f := Rat.castHom ℂ)

lemma cq_J [DecidableEq n] : cq (J n ℚ) = J n ℂ := map_J n (Rat.castHom ℂ)

lemma cq_transpose (q : Matrix m n ℚ) : cq qᵀ = (cq q)ᴴ := by ext; simp [cq]

lemma cq_injective : Function.Injective (cq (m := m) (n := n)) :=
  Matrix.map_injective Rat.cast_injective

lemma darboux_cq [Fintype n] [DecidableEq n] {A : Matrix n n ℚ}
    (hs : (cq A)ᴴ = -cq A) (hu : IsUnit (cq A)) :
    ∃ (g : ℕ) (Q : Matrix (Idx g) n ℚ),
      Fintype.card n = Fintype.card (Idx g) ∧
      (cq Q)ᴴ * J (Fin g) ℂ * cq Q = cq A := by
  have hs' : Aᵀ = -A := by
    apply cq_injective
    rw [cq_transpose, hs]
    ext; simp [cq]
  have hu' : IsUnit A := by
    have he : (Rat.castHom ℂ) A.det = (cq A).det := (Rat.castHom ℂ).map_det A
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← he, Ne, map_eq_zero] at hu
    exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu)
  obtain ⟨g, P, Q, hp, hq, h⟩ := darboux_matrix A hs' hu'
  refine ⟨g, Q, ?_, ?_⟩
  · have he := trace_mul_comm P Q
    rw [hp, hq, trace_one, trace_one] at he
    exact_mod_cast he
  · rw [← cq_J, ← cq_transpose, ← cq_mul, ← cq_mul, ← h,
      Matrix.mul_assoc, Matrix.mul_assoc, hp, Matrix.mul_one,
      ← Matrix.mul_assoc, ← transpose_mul, hp, transpose_one, Matrix.one_mul]

lemma exists_polar_cm (p : ι → CMType E) :
    ∃ (g : ℕ) (u : ι → Idx g → E), PolarCM p u := by
  obtain ⟨v, w, hw⟩ := exists_dual_cols ι E
  choose a ha using fun i => exists_phase_sign (p i)
  let d := fun s : Slots ι E => s.2 (a s.1)
  have hd : IsUnit (diagonal d) := by
    rw [isUnit_diagonal]
    apply IsUnit.of_mul_eq_one d⁻¹
    ext1 x
    change d x * (d x)⁻¹ = 1
    apply mul_inv_cancel₀
    obtain ⟨i, σ⟩ := x
    intro he
    simpa [show σ (a i) = 0 from he] using (ha i σ).2
  obtain ⟨A, hA⟩ := trace_product w w a
  let V := colsMat (embCols v)
  let W := colsMat (embCols w)
  have e : cq A = W * diagonal d * Wᴴ := hA.symm
  have hG : Vᴴ * cq A * V = diagonal d := by
    change Wᴴ * V = 1 at hw
    have hw' : Vᴴ * W = 1 := by simpa using congrArg conjTranspose hw
    rw [e, Matrix.mul_assoc, Matrix.mul_assoc _ Wᴴ, hw, Matrix.mul_one,
      ← Matrix.mul_assoc, hw', Matrix.one_mul]
  have hu : IsUnit (cq A) := by
    rw [← hG] at hd
    exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hd).1).2
  have hs : (cq A)ᴴ = -cq A := by
    have he : star d = -d := funext fun (i, σ) => (ha i σ).1
    simp [e, diagonal_conjTranspose, he, Matrix.mul_assoc]
    rw [show diagonal (-d) = -diagonal d from (diagonal_neg d).symm,
      Matrix.neg_mul, Matrix.mul_neg]
  obtain ⟨g, Q, hc, hQ⟩ := darboux_cq hs hu
  let u := fun i => Q.map Rat.cast *ᵥ v i
  have he : colsMat (embCols u) = cq Q * V := by
    ext i j
    simp [u, cq, V, mul_apply, embCols, colsMat_apply, mulVec, dotProduct]
  have hG' : (colsMat (embCols u))ᴴ * (J (Fin g) ℂ * colsMat (embCols u)) = diagonal d := by
    rw [he, conjTranspose_mul, ← hG, ← hQ]
    simp only [Matrix.mul_assoc]
  have eij (i j) : jp (embCols u i) (embCols u j) = diagonal d i j :=
    congrArg (fun M => M i j) hG'
  refine ⟨g, u, polar_cm hc (fun i j h => by rw [eij, diagonal_apply_ne _ h]) ?_⟩
  rintro ⟨i, σ⟩
  rw [eij, diagonal_apply_eq]
  exact (ha i σ).2

theorem RealizeType.assemblyStep : RealizeType where
  realize {E} _ _ _ p := by
    obtain ⟨g, u, h⟩ := exists_polar_cm (fun _ : Unit => p)
    refine ⟨g, _, u (), h.isSiegel, ?_, h.pure_type (), ?_, h.isCM⟩
    · intro he
      let σ : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
      apply h.nonzero ((), σ)
      ext; simp [embCols, he]
    · exact ⟨h.basis.reindex (Equiv.uniqueProd _ _),
        fun σ => (Basis.reindex_apply _ _ _).trans (h.basis_apply _)⟩

/-- Pairing over E using CM conjugation. -/
def jpCM (v w : Idx g → E) : E :=
  (complexConj E ∘ v) ⬝ᵥ J (Fin g) E *ᵥ w

lemma map_jpCM (σ : E →+* ℂ) (v w : Idx g → E) :
    σ (jpCM v w) = jp (σ ∘ v) (σ ∘ w) := by
  simp [jpCM, jp, dotProduct, σ.map_mulVec, map_J]

lemma mode_emb_rational (u : ι → Idx g → E) (r : ι → E) :
    ∃ A : Matrix (Idx g) (Idx g) ℚ,
      mode (embCols u) (fun s => s.2 (r s.1)) = cq A := by
  let a := fun i => r i / jpCM (u i) (u i)
  obtain ⟨A, hA⟩ := trace_product u u a
  refine ⟨A * J (Fin g) ℚ, ?_⟩
  change _ = cq A at hA
  rw [mode, cq_mul, cq_J, ← hA]
  congr 2
  ext
  simp [colsMat_apply, embCols, a, map_jpCM, mul_comm]

lemma PolarCM.exists_action (h : PolarCM p u) :
    ∃ f : E → Matrix (Idx g) (Idx g) ℚ, ∀ r i (σ : E →+* ℂ),
      cq (f r) *ᵥ (σ ∘ u i) = σ r • (σ ∘ u i) := by
  choose f hf using fun r => mode_emb_rational u (fun _ => r)
  refine ⟨f, fun r i σ => ?_⟩
  rw [← hf]
  exact h.mode_mulVec _ (i, σ)

end OAI.NumberTheory.Transcendence.Exponential.Siegel
