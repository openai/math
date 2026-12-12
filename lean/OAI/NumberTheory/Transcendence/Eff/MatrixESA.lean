module

public import OAI.NumberTheory.Transcendence.Eff.MatrixSA
public import OAI.NumberTheory.Transcendence.Geo.SA.EffDet

/-! # Matrix and unit operations for effective semialgebraicity

`esa_eff` knows many matrix operations, also indexed access.
Use `eff_apply esa.of_matrix` for entrywise proof.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective

open Matrix
open scoped Kronecker

/-- Index type with representation. -/
local macro "EIDX " xs:ident+ ", " t:term : term => do
  xs.foldrM (init := t) fun x t =>
    `(ALL ($x:ident : Type) [ERep $x], $t)

@[effect] lemma esa.matrix_of_symm :
    Can (ECODE X R, EIDX m n, SAINPUT f : X → Matrix m n R,
      esa (fun x => of.symm (f x))) := by
  eff_intro' X R m n f
  eff_change esa f
  eff

lemma esa.of_matrix :
    Can (ECODE X R, EIDX m n, ALL f : X → Matrix m n R,
      (INPUT i j, esa (fun x => f x i j)) ⟶ₑ esa f) := by
  eff_intro' X R m n f
  eff_change esa (fun x i j => f x i j)
  eff_apply pi
  eff_intro i
  eff_apply pi
  eff

variable [ESABase]

@[effect] lemma saEq.matrix :
    Can (ECODE R, EIDX m n,
      listAll m ⟶ₑ listAll n ⟶ₑ saEq R ⟶ₑ saEq (Matrix m n R)) := by
  eff_intro' R m n
  eff_change saEq (m → n → R)
  eff

@[effect] lemma saQuant.matrix :
    Can (ECODE R, EIDX m n,
      finData m ⟶ₑ finData n ⟶ₑ saQuant R ⟶ₑ saQuant (Matrix m n R)) := by
  eff_intro' R m n
  eff_change saQuant (m → n → R)
  eff

@[effect] lemma saAdd.matrix :
    Can (ECODE R, EIDX m n, ALL [Zero R] [Add R],
      saAdd R ⟶ₑ saAdd (Matrix m n R)) := by
  eff_intro' R m n
  eff_change saAdd (m → n → R)
  eff

@[effect] lemma saNeg.matrix :
    Can (ECODE R, EIDX m n, ALL [Neg R],
      saNeg R ⟶ₑ saNeg (Matrix m n R)) := by
  eff_intro' R m n
  eff_change saNeg (m → n → R)
  eff

@[effect] lemma saSMul.matrix :
    Can (ECODE R, EIDX m n, ECODE S, ALL [SMul S R],
      saSMul S R ⟶ₑ saSMul S (Matrix m n R)) := by
  eff_intro' R m n S
  eff_change saSMul S (m → n → R)
  eff

namespace esa

@[effect] lemma matrix_transpose :
    Can (ECODE X R, EIDX m n, SAINPUT f : X → Matrix m n R,
      esa (fun x => (f x)ᵀ)) := by
  unfold Matrix.transpose
  esa_eff

@[effect] lemma matrix_submatrix :
    Can (ECODE X R, EIDX m n l p, SAINPUT f : X → Matrix m n R,
      INPUT (a : l → m) (b : p → n), esa (fun x => (f x).submatrix a b)) := by
  unfold Matrix.submatrix
  esa_eff

@[effect] lemma matrix_reindex :
    Can (ECODE X R, EIDX m n l p, SAINPUT f : X → Matrix m n R,
      INPUT (a : m ≃ l) (b : n ≃ p), esa (fun x => reindex a b (f x))) := by
  simp only [reindex_apply]
  esa_eff

@[effect] lemma matrix_fromBlocks :
    Can (ECODE X R, EIDX m n l p,
      SAINPUT f : X → Matrix m n R, SAINPUT g : X → Matrix m p R,
      SAINPUT h : X → Matrix l n R, SAINPUT k : X → Matrix l p R,
      esa (fun x => fromBlocks (f x) (g x) (h x) (k x))) := by
  eff_intro' X R m n l p f g h k
  esa_via fun x => of <| Sum.elim
    (fun i => Sum.elim (f x i) (g x i))
    (fun i => Sum.elim (h x i) (k x i))
  · esa_eff
  · ext x (i|i) (j|j) <;> rfl

@[effect] lemma matrix_diagonal :
    Can (ECODE X R, EIDX n, ALL [Zero R] [Add R] [DecidableEq n],
      saAdd R ⟶ₑ decEqE n ⟶ₑ
      SAINPUT f : X → n → R, esa (fun x => diagonal (f x))) := by
  eff_intro' X R n f
  eff_apply of_matrix
  eff_intro i j
  eff_cases h : i = j
  · eff
  · simp only [h, diagonal_apply_eq]
    esa_eff
  · simp only [diagonal_apply_ne _ h]
    esa_eff

@[effect] lemma matrix_one :
    Can (ECODE X R, EIDX n, ALL [Zero R] [Add R] [One R] [Mul R] [DecidableEq n],
      saAdd R ⟶ₑ saMul R ⟶ₑ decEqE n ⟶ₑ
      esa (fun _ : X => (1 : Matrix n n R))) := by
  eff_intro' X R n
  eff_change esa (fun _ : X => diagonal (fun _ : n => (1 : R)))
  esa_eff

@[effect] lemma matrix_blockDiagonal' :
    Can (ECODE X R, EIDX m, ALL [Zero R] [Add R] [DecidableEq m]
      (n p : m → Type) [∀ i, ERep (n i)] [∀ i, ERep (p i)],
      saAdd R ⟶ₑ decEqE m ⟶ₑ SAINPUT f : X → ∀ i, Matrix (n i) (p i) R,
      esa (fun x => blockDiagonal' (f x))) := by
  eff_intro' X R m n p f
  eff_apply of_matrix
  eff_intro (r,hr) (c,hc)
  obtain ⟨i,a⟩ := r
  obtain ⟨j,b⟩ := c
  eff_change getE i ∧ₑ getE a at hr
  eff_change getE j ∧ₑ getE b at hc
  eff_cases h : i = j
  · eff
  · subst j
    simp only [blockDiagonal'_apply_eq]
    esa_eff
  · simp only [blockDiagonal'_apply_ne _ _ _ h]
    esa_eff

@[effect] lemma dot_product :
    Can (ECODE X R, EIDX n, ALL [Semiring R] [Fintype n],
      saAdd R ⟶ₑ saMul R ⟶ₑ finData n ⟶ₑ
      SAINPUT f g : X → n → R, esa (fun x => f x ⬝ᵥ g x)) := by
  unfold dotProduct
  esa_eff

@[effect] lemma matrix_mul :
    Can (ECODE X R, EIDX m n p, ALL [Semiring R] [Fintype n],
      saAdd R ⟶ₑ saMul R ⟶ₑ finData n ⟶ₑ
      SAINPUT f : X → Matrix m n R, SAINPUT g : X → Matrix n p R,
      esa (fun x => f x * g x)) := by
  eff_intro' X R m n p f g
  eff_apply of_matrix
  simp only [Matrix.mul_apply]
  esa_eff

@[effect] lemma matrix_mulVec :
    Can (ECODE X R, EIDX m n, ALL [Semiring R] [Fintype n],
      saAdd R ⟶ₑ saMul R ⟶ₑ finData n ⟶ₑ
      SAINPUT f : X → Matrix m n R, SAINPUT g : X → n → R,
      esa (fun x => f x *ᵥ g x)) := by
  unfold Matrix.mulVec
  esa_eff

@[effect] lemma matrix_vecMul :
    Can (ECODE X R, EIDX m n, ALL [Semiring R] [Fintype m],
      saAdd R ⟶ₑ saMul R ⟶ₑ finData m ⟶ₑ
      SAINPUT f : X → m → R, SAINPUT g : X → Matrix m n R,
      esa (fun x => f x ᵥ* g x)) := by
  unfold Matrix.vecMul
  esa_eff

@[effect] lemma matrix_trace :
    Can (ECODE X R, EIDX n, ALL [AddCommMonoid R] [Fintype n],
      saAdd R ⟶ₑ finData n ⟶ₑ
      SAINPUT f : X → Matrix n n R, esa (fun x => (f x).trace)) := by
  simp only [Matrix.trace, diag_apply]
  esa_eff

@[effect] lemma matrix_kronecker :
    Can (ECODE X R, EIDX m n l p, ALL [One R] [Mul R],
      saMul R ⟶ₑ SAINPUT f : X → Matrix m n R, SAINPUT g : X → Matrix l p R,
      esa (fun x => f x ⊗ₖ g x)) := by
  eff_intro' X R m n l p f g
  eff_apply of_matrix
  simp only [kroneckerMap_apply]
  esa_eff

end esa

@[effect] lemma saMul.matrix :
    Can (ECODE R, EIDX n, ALL [Semiring R] [Fintype n] [DecidableEq n],
      saAdd R ⟶ₑ saMul R ⟶ₑ finData n ⟶ₑ saMul (Matrix n n R)) := by
  eff_intro' R n
  eff_unbox
  esa_eff

omit [ESABase] in
@[effect] lemma esa.matrix_map :
    Can (ECODE X R, EIDX m n,
      ALL (Y : Type) (f : X → Matrix m n Y) (g : X → Y → R),
      (INPUT i j, esa (fun x => g x (f x i j))) ⟶ₑ
      esa (fun x => (f x).map (g x))) := by
  eff_intro' X R m n Y f g
  eff_apply of_matrix
  simp only [Matrix.map_apply]
  eff

@[effect] lemma esa.ringHom_rat :
    Can (ECODE X R, ALL [DivisionRing R],
      saRing R ⟶ₑ saInv R ⟶ₑ ALL g : X → (ℚ →+* R),
      INPUT q, esa (fun x => g x q)) := by
  eff_intro' X R g q
  esa_via fun _ => (q : R)
  · esa_eff
  · funext x; simp

/-! ## Units -/

omit [ESABase] in
lemma esa.of_units :
    Can (ECODE X R, ALL [Monoid R] (f : X → Rˣ),
      esa (fun x => (f x).val) ⟶ₑ esa (fun x => (f x).inv) ⟶ₑ esa f) := by
  eff_intro' X R f
  eff_change esa (fun x => ((f x).val, (f x).inv))
  esa_eff

omit [ESABase] in
@[effect] lemma esa.units_pair_proj :
    Can (ECODE X R, ALL [Monoid R], SAINPUT f : X → Rˣ,
      esa (fun x => (f x).val) ∧ₑ esa (fun x => (f x).inv)) := by
  eff_intro' X R f +h
  let g : X → R × R := fun x => ((f x).val, (f x).inv)
  eff_change esa g at h
  eff_change esa (fun x => (g x).1) ∧ₑ esa (fun x => (g x).2)
  esa_eff

omit [ESABase] in
@[effect] lemma esa.units_mk :
    Can (ECODE X R, ALL [Monoid R], SAINPUT f g : X → R,
      ALL (h : ∀ x, f x * g x = 1) (k : ∀ x, g x * f x = 1),
      esa (fun x => Units.mk (f x) (g x) (h x) (k x))) := by
  eff_intro' X R f g h k
  eff_change esa (fun x => (f x, g x))
  esa_eff

@[effect] lemma saInv.units :
    Can (ECODE R, ALL [Monoid R], saInv Rˣ) := by
  eff_intro' R
  eff_unbox
  eff_change esa (fun u : Rˣ => (u.inv, u.val))
  esa_eff

@[effect] lemma saMul.units :
    Can (ECODE R, ALL [Monoid R], saMul R ⟶ₑ saMul Rˣ) := by
  eff_intro' R
  eff_unbox
  eff_change esaC ((1,1) : R × R) ∧ₑ
    esa (fun z : Rˣ × Rˣ => (z.1.val * z.2.val, z.2.inv * z.1.inv))
  esa_eff

@[effect] lemma saEq.units :
    Can (ECODE R, ALL [Monoid R], saEq R ⟶ₑ saEq Rˣ) := by
  eff_intro' R
  eff_apply of_injective _ _ Units.val Units.val_injective
  · esa_eff
  · esa_eff

@[effect] lemma saQuant.units :
    Can (ECODE R, ALL [Monoid R], saQuant R ⟶ₑ saEq R ⟶ₑ saMul R ⟶ₑ saQuant Rˣ) := by
  eff_intro' R
  eff_apply of_surjective _ _ _ (Geo.SA.unitsEquiv R).symm.surjective
  · eff_change esa (fun z : {p : R × R // p.1 * p.2 = 1 ∧ p.2 * p.1 = 1} => z.val)
    esa_eff
  · esa_eff

namespace esa

lemma of_units_val :
    Can (ECODE X R, ALL [Monoid R] (f : X → Rˣ),
      saQuant R ⟶ₑ saEq R ⟶ₑ saMul R ⟶ₑ
      esa (fun x => (f x).val) ⟶ₑ esa f) := by
  eff_intro' X R f
  eff_apply lift _ _ _ Units.val Units.val_injective
  all_goals esa_eff

@[effect] lemma isUnit :
    Can (ECODE X R, ALL [Monoid R],
      saQuant R ⟶ₑ saEq R ⟶ₑ saMul R ⟶ₑ
      SAINPUT f : X → R, esa (fun x => IsUnit (f x))) := by
  simp only [isUnit_iff_exists]
  esa_eff

@[effect] lemma ring_inverse :
    Can (ECODE X R, ALL [MonoidWithZero R] [Add R],
      saQuant R ⟶ₑ saEq R ⟶ₑ saMul R ⟶ₑ saAdd R ⟶ₑ
      SAINPUT f : X → R, esa (fun x => Ring.inverse (f x))) := by
  eff_intro' X R f
  eff_apply of_graph
  · eff
  esa_via fun z => (∃ u : Rˣ, u.val = f z.1 ∧ u.inv = z.2) ∨
    (¬ IsUnit (f z.1) ∧ 0 = z.2)
  · esa_eff
  · ext ⟨x,y⟩; dsimp only; constructor
    · rintro (⟨u,h,rfl⟩|⟨h,rfl⟩)
      · rw [← h]; exact Ring.inverse_unit u
      · exact Ring.inverse_non_unit _ h
    · rintro rfl
      by_cases h : IsUnit (f x)
      · exact .inl ⟨h.unit, rfl, (Ring.inverse_unit h.unit).symm⟩
      exact .inr ⟨h,(Ring.inverse_non_unit _ h).symm⟩

@[effect] lemma GL_det :
    Can (ECODE X R, EIDX n, ALL [CommRing R] [Fintype n] [DecidableEq n],
      saRing R ⟶ₑ finData n ⟶ₑ SAINPUT f : X → GL n R,
      esa (fun x => (f x).det)) := by
  eff_intro' X R n f
  eff_change esa (fun x => ((f x).val.det, (f x).inv.det))
  esa_eff

omit [ESABase] in
@[effect] lemma GL_map :
    Can (ECODE X R, EIDX n,
      ALL (Y : Type) [CommRing Y] [CommRing R] [Fintype n] [DecidableEq n]
        (f : X → GL n Y) (g : X → (Y →+* R)),
      esa (fun x => (f x).val.map (g x)) ⟶ₑ
      esa (fun x => (f x).inv.map (g x)) ⟶ₑ
      esa (fun x => GeneralLinearGroup.map (g x) (f x))) := by
  eff_intro' X R n Y f g
  eff_change esa (fun x => ((f x).val.map (g x), (f x).inv.map (g x)))
  eff

end esa

@[effect] lemma saInv.matrix :
    Can (ECODE R, EIDX n, ALL [CommRing R] [Fintype n] [DecidableEq n],
      saQuant R ⟶ₑ saEq R ⟶ₑ saMul R ⟶ₑ saAdd R ⟶ₑ finData n ⟶ₑ
      saInv (Matrix n n R)) := by
  eff_intro' R n
  eff_unbox
  simp only [nonsing_inv_eq_ringInverse]
  esa_eff

/-! ### Example

Do a list of rational matrices have a common block of a given type?
-/

example :
    Can (EIDX m n, ALL [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n],
      finData m ⟶ₑ finData n ⟶ₑ INPUT u : List (Matrix m m ℚ × Matrix (m ⊕ n) (m ⊕ n) ℚ),
      getE (∃ g : GL (m ⊕ n) ℂ, ∀ a ∈ u, ∃ B : Matrix n n ℂ,
        a.2.map (algebraMap ℚ ℂ) = g.val *
          fromBlocks (a.1.map (algebraMap ℚ ℂ)) 0 0 B * g.inv)) := by
  eff_intro' m n u
  eff_apply esa.decide
  esa_eff

end OAI.NumberTheory.Transcendence.Effective
