module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Linear

/-!
# Symplectic bases over a field

Standard linear Darboux lemma, needed to convert polarized Hodge structures to Siegel coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open LinearMap (BilinForm)
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {B : BilinForm K V}

/-- Standard symplectic partial frame, in two halves u,v. -/
private structure Frame (B : BilinForm K V) (g : ℕ) where
  u : Fin g → V
  v : Fin g → V
  uu : ∀ i j, B (u i) (u j) = 0
  vv : ∀ i j, B (v i) (v j) = 0
  vu : ∀ i j, B (v i) (u j) = if i = j then 1 else 0

variable {g : ℕ} (h : B.IsAlt)

private def Frame.vectors (f : Frame B g) : Fin g ⊕ Fin g → V := Sum.elim f.u f.v

include h

private lemma Frame.uv (f : Frame B g) (i j) :
    B (f.u i) (f.v j) = -(if i = j then 1 else 0) := by
  rw [← h.neg_eq, f.vu]
  simp [eq_comm]

private lemma Frame.pair (f : Frame B g) (i j) :
    B (f.vectors i) (f.vectors j) = J (Fin g) K i j := by
  cases i <;> cases j <;> simp [vectors, J, f.uu, f.vv, f.vu, f.uv h, one_apply]

private lemma Frame.pair_comb (f : Frame B g) (c : Fin g ⊕ Fin g → K) (i) :
    B (f.vectors i) (∑ j, c j • f.vectors j) = (J (Fin g) K *ᵥ c) i := by
  rw [map_sum]
  simp [f.pair h, mulVec, dotProduct, mul_comm]

private lemma Frame.li (f : Frame B g) : LinearIndependent K f.vectors := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hj : J (Fin g) K *ᵥ c = 0 := by
    ext i
    rw [← f.pair_comb h, hc, map_zero]
    rfl
  have hu := congrArg ((J (Fin g) K).mulVec) hj
  rw [mulVec_mulVec, J_squared] at hu
  intro i
  simpa [neg_mulVec] using congrFun hu i

private lemma Frame.residual (f : Frame B g) (z : V) :
    ∃ c : Fin g ⊕ Fin g → K,
      ∀ i, B (f.vectors i) (z - ∑ j, c j • f.vectors j) = 0 := by
  let a i := B (f.vectors i) z
  refine ⟨-((J (Fin g) K) *ᵥ a), fun i => ?_⟩
  rw [map_sub, f.pair_comb h, mulVec_neg, mulVec_mulVec, J_squared]
  simp [a, neg_mulVec]

private lemma Frame.extend (f : Frame B g) (x y : V)
    (hx : ∀ i, B (f.vectors i) x = 0)
    (hy : ∀ i, B (f.vectors i) y = 0)
    (hxy : B x y = 1) :
    Nonempty (Frame B (g + 1)) := by
  have hfx : ∀ i, B x (f.vectors i) = 0 := by intro i; rw [← h.neg_eq, hx, neg_zero]
  have hfy : ∀ i, B y (f.vectors i) = 0 := by intro i; rw [← h.neg_eq, hy, neg_zero]
  simp only [vectors, Sum.forall, Sum.elim_inl, Sum.elim_inr] at hx hy hfx hfy
  refine ⟨⟨Fin.cons y f.u, Fin.cons x f.v, ?_, ?_, ?_⟩⟩
  all_goals
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [hx, hy, hfx, hfy, h.self_eq_zero, hxy, Ne.symm (Fin.succ_ne_zero _), f.uu, f.vv, f.vu]

private lemma Frame.total (f : Frame B g) (hmax : ¬ Nonempty (Frame B (g + 1)))
    (hsep : LinearMap.SeparatingLeft B) :
    ⊤ ≤ Submodule.span K (Set.range f.vectors) := by
  have hor (x) (hx : ∀ i, B (f.vectors i) x = 0) : x = 0 := by
    refine hsep x (fun y => ?_)
    by_contra hne
    let z := (B x y)⁻¹ • y
    obtain ⟨c, hc⟩ := f.residual h z
    apply hmax
    apply f.extend h x _ hx hc
    have he (i) : B x (f.vectors i) = 0 := by rw [← h.neg_eq, hx, neg_zero]
    simp [z, map_sum, hne, he]
  intro z _
  obtain ⟨c, hc⟩ := f.residual h z
  rw [sub_eq_zero.mp (hor _ hc)]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i)))

/-- Symplectic basis for a nondegenerate alternating form. -/
theorem darboux [FiniteDimensional K V] (hsep : LinearMap.SeparatingLeft B) :
    ∃ (g : ℕ) (b : Basis (Fin g ⊕ Fin g) K V),
      LinearMap.BilinForm.toMatrix b B = J (Fin g) K := by
  let S := {g | Nonempty (Frame B g)}
  have hne : S.Nonempty :=
    ⟨0, ⟨⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩⟩
  have hb : BddAbove S := by
    refine ⟨finrank K V, ?_⟩
    rintro g ⟨f⟩
    have hl := (f.li h).fintype_card_le_finrank
    simp at hl
    exact (Nat.le_add_right _ _).trans hl
  obtain ⟨f⟩ := Nat.sSup_mem hne hb
  have hmax : sSup S + 1 ∉ S := fun hs => (Nat.lt_irrefl _ (le_csSup hb hs))
  refine ⟨sSup S, Basis.mk (f.li h) (f.total h hmax hsep), ?_⟩
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, Basis.coe_mk, f.pair h]

omit h

theorem darboux_matrix [NeZero (2 : K)] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hskew : Aᵀ = -A) (hu : IsUnit A) :
    ∃ (g : ℕ) (P : Matrix n (Fin g ⊕ Fin g) K) (Q : Matrix (Fin g ⊕ Fin g) n K),
      P * Q = 1 ∧ Q * P = 1 ∧ Pᵀ * A * P = J (Fin g) K := by
  have ha : (Matrix.toBilin' A).IsAlt := by
    intro x
    rw [Matrix.toBilin'_apply']
    have he : -(x ⬝ᵥ A *ᵥ x) = x ⬝ᵥ A *ᵥ x := by
      rw [← dotProduct_neg, ← neg_mulVec, ← hskew, dotProduct_mulVec,
        vecMul_transpose, dotProduct_comm]
    have hz : (2 : K) * (x ⬝ᵥ A *ᵥ x) = 0 := by
      rw [two_mul]
      exact add_eq_zero_iff_neg_eq.mpr he
    exact (mul_eq_zero.mp hz).resolve_left (NeZero.ne _)
  have hn := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
    ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  obtain ⟨g, b, hb⟩ := darboux ha hn.1
  refine ⟨g, (Pi.basisFun K n).toMatrix b, b.toMatrix (Pi.basisFun K n),
    by rw [Basis.toMatrix_mul_toMatrix]; simp,
    by rw [Basis.toMatrix_mul_toMatrix]; simp, ?_⟩
  have he := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix
    (Pi.basisFun K n) b (Matrix.toBilin' A)
  rwa [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin', hb] at he

/-! ## Application to polarized complex structures -/

variable {m n p : Type*}

abbrev rx (A : Matrix m n ℚ) : Matrix m n ℝ := A.map Rat.cast

lemma rx_zero : rx (0 : Matrix m n ℚ) = 0 := by ext; simp [rx]
lemma rx_one [DecidableEq n] : rx (1 : Matrix n n ℚ) = 1 :=
  Matrix.map_one _ (by simp) (by simp)
lemma rx_mul [Fintype n] (A : Matrix m n ℚ) (B : Matrix n p ℚ) :
    rx (A * B) = rx A * rx B :=
  Matrix.map_mul (f := Rat.castHom ℝ)
lemma rx_transpose (A : Matrix m n ℚ) : rx Aᵀ = (rx A)ᵀ := rfl
lemma rx_J [DecidableEq n] : rx (J n ℚ) = J n ℝ := map_J n (Rat.castHom ℝ)

variable [Fintype n] [DecidableEq n]

lemma valid_of_darboux
    (S F : Matrix n n ℝ) (hs : S * S = -1) (hpos : (F * S).PosDef)
    (P : Matrix n (Idx g) ℝ) (Q : Matrix (Idx g) n ℝ)
    (hp : P * Q = 1) (hq : Q * P = 1) (hf : Pᵀ * F * P = J (Fin g) ℝ) :
    Valid (Q * S * P) := by
  have hinj : Function.Injective (mulVec P) := by
    intro x y e
    have := congrArg (mulVec Q) e
    simpa [mulVec_mulVec, hq] using this
  have he : P * (Q * S * P) = S * P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc P, hp, Matrix.one_mul]
  constructor
  · rw [Matrix.mul_assoc, he, Matrix.mul_assoc, ← Matrix.mul_assoc S, hs]
    simp [hq]
  · rw [← hf, Matrix.mul_assoc, he, ← Matrix.mul_assoc, Matrix.mul_assoc _ F,
      ← conjTranspose_eq_transpose_of_trivial]
    exact hpos.conjTranspose_mul_mul_same hinj

lemma rx_unit (F : Matrix n n ℚ) : IsUnit (rx F) ↔ IsUnit F := by
  have he : (rx F).det = (Rat.castHom ℝ) F.det := ((Rat.castHom ℝ).map_det F).symm
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det F, he]
  simp [isUnit_iff_ne_zero]

/-- Rational symplectic normalization of a polarized complex structure. -/
theorem siegel_normalize
    (S : Matrix n n ℝ) (F : Matrix n n ℚ)
    (hs : S * S = -1) (hskew : Fᵀ = -F) (hpos : (rx F * S).PosDef) :
    ∃ (g : ℕ) (P : Matrix n (Idx g) ℚ) (Q : Matrix (Idx g) n ℚ) (τ : Mat g),
      P * Q = 1 ∧ Q * P = 1 ∧ Pᵀ * F * P = J (Fin g) ℚ ∧
      IsSiegel τ ∧ rx P * C τ = S * rx P := by
  obtain ⟨g, P, Q, hp, hq, hf⟩ := darboux_matrix F hskew
    ((rx_unit _).mp (isUnit_of_mul_isUnit_left hpos.isUnit))
  have hp' : rx P * rx Q = 1 := by rw [← rx_mul, hp, rx_one]
  have hv := valid_of_darboux S (rx F) hs hpos (rx P) (rx Q) hp'
    (by rw [← rx_mul, hq, rx_one])
    (by rw [← rx_transpose, ← rx_mul, ← rx_mul, hf, rx_J])
  refine ⟨g, P, Q, _, hp, hq, hf, hv.ofC_siegel, ?_⟩
  rw [hv.C_ofC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp', Matrix.one_mul]

end OAI.NumberTheory.Transcendence.Exponential.Siegel
