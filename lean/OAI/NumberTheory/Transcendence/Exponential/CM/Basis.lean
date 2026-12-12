module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Type

/-!
# Embeddings basis and CM actions

Choosing rational coordinates (a basis b of a number field E) gives
dual coordinates on its dual. In these coordinates, the vectors
`x ∘ b`, as x runs over all embeddings, form a basis on the
complexification. This file packages the relevant linear algebra.

* `embBasis`: splitting basis on the dual; inverse via trace dual.
* `dualAction`: E-action on the dual. Any field action on a rational
  vector space of dimension the degree is of this form, for some b.
* The commutant consists of diagonal matrices (in the splitting basis).
  Thus a real complex structure commuting with the action determines
  a CM type. Conversely if the basis vector has pure type then we have
  commutation with the field.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential

open Module Matrix NumberField

variable {n E : Type*} [Fintype n] [Field E] [NumberField E]

/-! ## Splitting basis -/

lemma sum_embeddings (r : E) :
    ∑ x : E →+* ℂ, x r = Algebra.trace ℚ E r :=
  ((RingHom.equivRatAlgHom E ℂ).sum_comp (fun x : E →ₐ[ℚ] ℂ => x r)).trans
    (trace_eq_sum_embeddings ℂ).symm

lemma sum_embeddings_smul [DecidableEq n] (b : Basis n ℚ E) (z : n → ℂ) :
    ∑ x : E →+* ℂ, ((x ∘ b.traceDual) ⬝ᵥ z) • (x ∘ b) = z := by
  funext i
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_right_comm _ (z _), ← map_mul, ← Finset.sum_mul, sum_embeddings]
  simp [apply_ite Rat.cast]

/-- Splitting basis. -/
def embBasis (b : Basis n ℚ E) : Basis (E →+* ℂ) ℂ (n → ℂ) :=
  basisOfTopLeSpanOfCardEqFinrank (fun x => x ∘ b) (by
    classical
    intro z _
    rw [← sum_embeddings_smul b z]
    exact Submodule.sum_mem _ (fun x _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self x))))
    (by rw [Embeddings.card, finrank_pi, finrank_eq_card_basis b])

@[simp] lemma embBasis_apply (b : Basis n ℚ E) (x) :
    embBasis b x = x ∘ b := by simp [embBasis]

lemma embBasis_repr [DecidableEq n] (b : Basis n ℚ E) (z) (x) :
    (embBasis b).repr z x = (x ∘ b.traceDual) ⬝ᵥ z := by
  have h := (embBasis b).repr_sum_self (fun y => (y ∘ b.traceDual) ⬝ᵥ z)
  simpa [sum_embeddings_smul] using congrFun h x

open scoped Classical in
lemma dotProduct_embeddings_traceDual [DecidableEq n] (b : Basis n ℚ E)
    (x y : E →+* ℂ) :
    (x ∘ b.traceDual) ⬝ᵥ (y ∘ b) = if y = x then 1 else 0 := by
  rw [← embBasis_repr, ← embBasis_apply b y, Basis.repr_self, Finsupp.single_apply]

lemma comp_basis_ne_zero (b : Basis n ℚ E) (x : E →+* ℂ) : x ∘ b ≠ 0 := by
  simpa using (embBasis b).ne_zero x

/-- If conjugates form a basis, so do the coordinates. -/
lemma exists_basis_of_embeddings (v : n → E)
    (B : Basis (E →+* ℂ) ℂ (n → ℂ)) (h : ∀ x, B x = x ∘ v) :
    ∃ b : Basis n ℚ E, ⇑b = v := by
  classical
  have card : Fintype.card n = finrank ℚ E := by
    rw [← Embeddings.card E ℂ, ← finrank_eq_card_basis B, finrank_pi]
  have : Nonempty n := Fintype.card_pos_iff.mp (card.symm ▸ finrank_pos)
  suffices li : LinearIndependent ℚ v from
    ⟨basisOfLinearIndependentOfCardEqFinrank li card, by simp⟩
  refine Fintype.linearIndependent_iff.mpr (fun c hc i => ?_)
  let w := fun j => (c j : ℂ)
  have zero (x) : w ⬝ᵥ B x = 0 := by
    rw [h]
    simpa [dotProduct, w, Rat.smul_def] using congrArg x hc
  have hz : w i = 0 := by
    rw [← dotProduct_single_one w, ← B.sum_repr (Pi.single i 1)]
    simp only [dotProduct_sum, dotProduct_smul, zero, smul_zero, Finset.sum_const_zero]
  exact_mod_cast show (c i : ℂ) = 0 from hz

/-! ## Dual multiplication -/

variable [DecidableEq n]

/-- The contragredient (transposed, not inverse-transposed) action
of the field. -/
def dualAction (b : Basis n ℚ E) : E →+* Matrix n n ℚ where
  toFun r := (Algebra.leftMulMatrix b r)ᵀ
  map_one' := by simp
  map_zero' := by simp
  map_mul' r s := by rw [mul_comm r s, map_mul, transpose_mul]
  map_add' _ _ := by simp

lemma dualAction_apply (b : Basis n ℚ E) (r i j) :
    dualAction b r i j = b.repr (r * b i) j :=
  Algebra.leftMulMatrix_eq_repr_mul b r j i

lemma dualAction_mulVec (b : Basis n ℚ E) (r) (x : E →+* ℂ) :
    (dualAction b r).map Rat.cast *ᵥ (x ∘ b) = x r • (x ∘ b) := by
  funext i
  simpa [mulVec, dotProduct, dualAction_apply, Rat.smul_def] using
    congrArg x (b.sum_repr (r * b i))

lemma dualAction_eq_leftMul_traceDual (b : Basis n ℚ E) (r) :
    dualAction b r = Algebra.leftMulMatrix b.traceDual r := by
  ext i j
  calc
    _ = b.traceDual.traceDual.repr (r * b i) j := by
      rw [dualAction_apply, Basis.traceDual_traceDual]
    _ = _ := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, Basis.traceDual_repr_apply,
        Basis.traceDual_repr_apply, Algebra.traceForm_apply, Algebra.traceForm_apply,
        mul_right_comm]

/-- Given a degree-sized field action, choose basis coordinates (indeed,
normalized to a specified nonzero cyclic row covector). -/
lemma exists_basis_action_row (α : E →+* Matrix n n ℚ)
    (card : Fintype.card n = finrank ℚ E) (u : n → ℚ) (hu : u ≠ 0) :
    ∃ b : Basis n ℚ E, dualAction b = α ∧ ⇑(b.repr 1) = u := by
  let f : E →ₗ[ℚ] (n → ℚ) := {
    toFun := fun r => u ᵥ* α r
    map_add' := by intro; simp [vecMul_add]
    map_smul' := by intro r s; rw [map_rat_smul, vecMul_smul]; rfl }
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr ?_
    intro r hr
    by_contra ne
    apply hu
    change u ᵥ* α r = 0 at hr
    have h := congrArg (· ᵥ* α (r⁻¹)) hr
    simpa [vecMul_vecMul, ← map_mul, ne] using h
  let e := LinearEquiv.ofInjectiveOfFinrankEq f inj (by rw [finrank_pi, card])
  let b := Basis.ofEquivFun e
  have eq (r) : ⇑(b.repr r) = u ᵥ* α r := by rfl
  refine ⟨b, ?_, by simp [eq]⟩
  ext r i j
  rw [dualAction_apply, eq, mul_comm, map_mul, ← vecMul_vecMul, ← eq, Basis.repr_self]
  simp [vecMul, dotProduct, Finsupp.single_apply]

lemma exists_dualAction (α : E →+* Matrix n n ℚ) (card : Fintype.card n = finrank ℚ E) :
    ∃ b : Basis n ℚ E, dualAction b = α := by
  have : Nonempty n := Fintype.card_pos_iff.mp (card.symm ▸ finrank_pos)
  obtain ⟨b, h, _⟩ := exists_basis_action_row α card 1 one_ne_zero
  exact ⟨b, h⟩

namespace CMType

/-! ## Diagonalization -/

open scoped Classical
variable (b : Basis n ℚ E)

lemma ext_matrix {m : Type*} {A B : Matrix m n ℂ}
    (h : ∀ x : E →+* ℂ, A *ᵥ (x ∘ b) = B *ᵥ (x ∘ b)) : A = B := by
  apply Matrix.toLin'.injective
  refine (embBasis b).ext (fun x => ?_)
  rw [embBasis_apply]
  exact h x

/-- Algebra of matrices diagonal in the splitting basis. -/
def spectral : ((E →+* ℂ) → ℂ) →ₐ[ℂ] Matrix n n ℂ :=
  ((toLinAlgEquiv (embBasis b)).trans toLinAlgEquiv'.symm).toAlgHom.comp
    (diagonalAlgHom ℂ)

lemma spectral_mulVec (d) (x : E →+* ℂ) :
    spectral b d *ᵥ (x ∘ b) = d x • (x ∘ b) := by
  rw [← embBasis_apply]
  change toLinAlgEquiv' (toLinAlgEquiv'.symm
    (toLin (embBasis b) (embBasis b) (diagonal d))) _ = _
  rw [AlgEquiv.apply_symm_apply, toLin_self]
  simp [diagonal]

lemma spectral_eq_iff {d A} :
    spectral b d = A ↔ ∀ x : E →+* ℂ, A *ᵥ (x ∘ b) = d x • (x ∘ b) := by
  constructor
  · rintro rfl; exact spectral_mulVec b d
  · intro h; apply ext_matrix b; intro x; rw [spectral_mulVec, h]

lemma spectral_injective : Function.Injective (spectral b) := by
  intro d d' e
  funext x
  apply smul_left_injective ℂ (comp_basis_ne_zero b x)
  exact (spectral_mulVec b d x).symm.trans (e.symm ▸ spectral_mulVec b d' x)

lemma spectral_eval (r) : spectral b (fun x => x r) = (dualAction b r).map Rat.cast :=
  (spectral_eq_iff b).mpr (dualAction_mulVec b r)

lemma repr_mulVec_spectral (d) (z) (x) :
    (embBasis b).repr (spectral b d *ᵥ z) x = d x * (embBasis b).repr z x := by
  let B := embBasis b
  have h y : spectral b d *ᵥ B y = d y • B y := by
    rw [show B y = y ∘ b by simp [B]]
    exact spectral_mulVec b d y
  have eq : spectral b d *ᵥ z = ∑ y, (d y * B.repr z y) • B y := by
    conv_lhs => rw [← B.sum_repr z, mulVec_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [mulVec_smul, h, smul_smul, mul_comm]
  rw [eq]
  exact congrFun (B.repr_sum_self (fun y => d y * B.repr z y)) x

lemma spectral_single (x : E →+* ℂ) :
    spectral b (Pi.single x 1) = vecMulVec (x ∘ b) (x ∘ b.traceDual) := by
  apply (spectral_eq_iff b).mpr
  intro y
  rw [vecMulVec_mulVec, dotProduct_embeddings_traceDual, op_smul_eq_smul]
  by_cases h : y = x <;> simp [h]

lemma spectral_sum_rankOne (d) :
    spectral b d = ∑ x, d x • vecMulVec (x ∘ b) (x ∘ b.traceDual) := by
  simp_rw [← spectral_single, ← map_smul, ← map_sum]
  congr 1
  funext x
  simp [Finset.sum_apply, Pi.single_apply]

lemma projector_sum_dualAction (x : E →+* ℂ) :
    vecMulVec (x ∘ b) (x ∘ b.traceDual) =
      ∑ i, x (b.traceDual i) • (dualAction b (b i)).map Rat.cast := by
  simp_rw [← spectral_single, ← spectral_eval, ← map_smul, ← map_sum]
  congr 1
  funext y
  rw [Pi.single_apply, ← dotProduct_embeddings_traceDual b, Finset.sum_apply]
  rfl

lemma dual_eigenline {z : n → ℂ} {x : E →+* ℂ}
    (h : ∀ r, (dualAction b r).map Rat.cast *ᵥ z = x r • z) :
    z = (embBasis b).repr z x • (x ∘ b) := by
  have e : vecMulVec (x ∘ b) (x ∘ b.traceDual) *ᵥ z = z := by
    rw [projector_sum_dualAction, sum_mulVec]
    simp_rw [smul_mulVec, h, smul_smul, ← Finset.sum_smul]
    rw [show (∑ i, x (b.traceDual i) * x (b i)) = 1 by
      simpa [dotProduct] using dotProduct_embeddings_traceDual b x x]
    exact one_smul _ _
  rw [vecMulVec_mulVec, op_smul_eq_smul, ← embBasis_repr] at e
  exact e.symm

lemma dual_eigenline_row {u : n → ℂ} {x : E →+* ℂ}
    (h : ∀ r, u ᵥ* (dualAction b r).map Rat.cast = x r • u) :
    u = (u ⬝ᵥ (x ∘ b)) • (x ∘ b.traceDual) := by
  rw [dotProduct_comm]
  have e : (embBasis b.traceDual).repr u x = (x ∘ b) ⬝ᵥ u := by
    rw [embBasis_repr, Basis.traceDual_traceDual]
  rw [← e]
  apply dual_eigenline
  intro r
  rw [show dualAction b.traceDual r = (dualAction b r)ᵀ by
    rw [dualAction_eq_leftMul_traceDual b]; rfl]
  rw [transpose_map, mulVec_transpose, h]

/-- Would-be eigenvalues, linear coordinates on the commutant. -/
def spectralCoord (A : Matrix n n ℂ) (x : E →+* ℂ) : ℂ :=
  (embBasis b).repr (A *ᵥ (x ∘ b)) x

@[simp] lemma spectralCoord_spectral (d) : spectralCoord b (spectral b d) = d := by
  funext x
  rw [spectralCoord, repr_mulVec_spectral, ← embBasis_apply, Basis.repr_self,
    Finsupp.single_eq_same, mul_one]

lemma spectral_of_commute {A : Matrix n n ℂ}
    (h : ∀ r, Commute ((dualAction b r).map Rat.cast) A) :
    spectral b (spectralCoord b A) = A := by
  apply (spectral_eq_iff b).mpr
  intro x
  apply dual_eigenline
  intro r
  rw [mulVec_mulVec, (h r).eq, ← mulVec_mulVec, dualAction_mulVec, mulVec_smul]

lemma commute_iff_mem_range (A : Matrix n n ℂ) :
    (∀ r, Commute ((dualAction b r).map Rat.cast) A) ↔ A ∈ (spectral b).range := by
  constructor
  · intro h; exact ⟨_, spectral_of_commute b h⟩
  · rintro ⟨d, rfl⟩ r
    rw [← spectral_eval]
    exact (Commute.all _ _).map _

lemma spectralCoord_map (A : Matrix n n ℂ) (σ : ℂ →+* ℂ) (x) :
    spectralCoord b (A.map σ) (σ.comp x) = σ (spectralCoord b A x) := by
  rw [spectralCoord, spectralCoord, embBasis_repr, embBasis_repr, σ.map_dotProduct,
    show σ ∘ (A *ᵥ (x ∘ b)) = (A.map σ) *ᵥ (σ.comp x ∘ b) from funext (σ.map_mulVec _ _)]
  rfl

lemma map_spectral (σ : ℂ ≃+* ℂ) {d e : (E →+* ℂ) → ℂ}
    (h : ∀ x, e (σ.toRingHom.comp x) = σ (d x)) : (spectral b d).map σ = spectral b e := by
  symm
  apply (spectral_eq_iff b).mpr
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, σ.toRingHom.comp x = y := by
    refine ⟨σ.symm.toRingHom.comp y, ?_⟩
    ext; simp
  rw [h]
  funext i
  change ((spectral b d).map σ.toRingHom *ᵥ (σ.toRingHom ∘ x ∘ b)) i = _
  rw [← RingHom.map_mulVec, spectral_mulVec, Pi.smul_apply]
  exact map_mul σ _ _

/-! ## CM types and complex structures -/

variable {J : Matrix n n ℝ}

lemma basis_pure_iff_spectral (p : CMType E) :
    p.Pure J b ↔ spectral b p.weight = J.map Complex.ofReal :=
  (spectral_eq_iff b).symm

omit [DecidableEq n] in
private lemma real_commute_iff_complex (M : Matrix n n ℚ) :
    Commute (M.map Rat.cast) J ↔ Commute (M.map Rat.cast) (J.map Complex.ofReal) := by
  have h : (M.map Rat.cast).map Complex.ofRealHom = M.map Rat.cast := by ext; simp
  unfold Commute SemiconjBy
  rw [← (Matrix.map_injective Complex.ofRealHom.injective).eq_iff,
    Matrix.map_mul, Matrix.map_mul, h]
  rfl

lemma commute_of_basis_pure {p : CMType E} (h : p.Pure J b) (r) :
    Commute ((dualAction b r).map Rat.cast) J :=
  (real_commute_iff_complex _).mpr ((commute_iff_mem_range b _).mpr
    ⟨_, (basis_pure_iff_spectral b p).mp h⟩ r)

lemma spectralCoord_real_star (x) :
    spectralCoord b (J.map Complex.ofReal) (star x) =
      starRingEnd ℂ (spectralCoord b (J.map Complex.ofReal) x) := by
  rw [← spectralCoord_map]
  have e : (J.map Complex.ofReal).map (starRingEnd ℂ) = J.map Complex.ofReal := by ext; simp
  rw [e]
  rfl

lemma sq_eq_neg_one_iff_map :
    J * J = -1 ↔ J.map Complex.ofReal * J.map Complex.ofReal = -1 := by
  let f := (Complex.ofRealHom.mapMatrix (m := n))
  have he : Function.Injective f := Matrix.map_injective Complex.ofRealHom.injective
  rw [← he.eq_iff, map_mul, map_neg, map_one]
  rfl

/-- Existence of a CM type from a commuting complex structure. -/
lemma exists_basis_pure (h : ∀ r, Commute ((dualAction b r).map Rat.cast) J)
    (hJ : J * J = -1) : ∃ p : CMType E, p.Pure J b := by
  let d := spectralCoord b (J.map Complex.ofReal)
  have ed : spectral b d = J.map Complex.ofReal :=
    spectral_of_commute b (fun r => (real_commute_iff_complex _).mp (h r))
  have sq : d * d = -1 := by
    apply spectral_injective b
    rw [map_mul, ed, map_neg, map_one]
    exact sq_eq_neg_one_iff_map.mp hJ
  have cases (x) : d x = Complex.I ∨ d x = -Complex.I := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [Complex.I_sq, pow_two]
    exact congrFun sq x
  have ne : -Complex.I ≠ Complex.I := by
    intro hn
    have := congrArg Complex.im hn
    norm_num at this
  have es (x) : d (star x) = Complex.I ↔ d x ≠ Complex.I := by
    have conj : d (star x) = starRingEnd ℂ (d x) := spectralCoord_real_star b x
    rcases cases x with h'|h' <;> simp [conj, h', ne]
  let p : CMType E := ⟨{x | d x = Complex.I}, es⟩
  refine ⟨p, (basis_pure_iff_spectral b p).mpr ?_⟩
  have w : p.weight = d := by
    funext x
    rcases cases x with h'|h' <;> simp [weight, p, h', ne]
  rw [w, ed]

lemma sq_of_basis_pure {p : CMType E} (h : p.Pure J b) :
    J * J = -1 := by
  have sq : p.weight * p.weight = -1 := funext p.weight_mul_weight
  rw [sq_eq_neg_one_iff_map, ← (basis_pure_iff_spectral b p).mp h, ← map_mul, sq, map_neg,
    map_one]

/-- Complex structure attached to a type. -/
def structureMatrix (p : CMType E) : Matrix n n ℝ :=
  (spectral b p.weight).map Complex.re

lemma basis_pure_structureMatrix (p : CMType E) :
    p.Pure (structureMatrix b p) b := by
  have e : (spectral b p.weight).map (starRingEnd ℂ) = spectral b p.weight := by
    apply map_spectral b Complex.conjAe.toRingEquiv
    intro x
    change p.weight (star x) = starRingEnd ℂ _
    simp
  apply (basis_pure_iff_spectral b p).mpr
  ext i j
  have ec := congrArg (fun M => Complex.im (M i j)) e
  simp at ec
  simp [structureMatrix]
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

end CMType
end OAI.NumberTheory.Transcendence.Exponential
