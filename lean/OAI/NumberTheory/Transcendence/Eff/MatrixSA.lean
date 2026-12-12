module

public import OAI.NumberTheory.Transcendence.Eff.MatrixSADefs
public import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Semialgebraic operations on matrices and units

Closure rules for `sadef`. To access an entry manually use
`hf.matrix_app i j`.
-/

public section

namespace OAI.NumberTheory.Transcendence.Geo.SA

open Matrix
open scoped Kronecker

variable {k : Set ℝ} {X R S : Type*} [SACoord X] [SACoord R] [SACoord S]

section Matrix
variable {l m n p : Type*} {f : X → Matrix m n R}

set_option backward.isDefEq.respectTransparency false in
/-- Entry criterion. -/
lemma matrix_iff : SA k f ↔ ∀ i j, SA k (fun x ↦ f x i j) := by
  change SA k (Y := m → n → R) f ↔ _
  simp only [pi_iff]

lemma matrix_app (hf : SA k f) (i : m) (j : n) : SA k (fun x ↦ f x i j) :=
  matrix_iff.mp hf i j

@[sadef]
lemma matrix_of {g : X → m → n → R} (hg : SA k g) : SA k (fun x ↦ of (g x)) :=
  hg

@[sadef]
lemma matrix_of_symm (hf : SA k f) : SA k (fun x ↦ of.symm (f x)) :=
  hf

instance [Finite m] [Finite n] [SAObject k R] : SAObject k (Matrix m n R) :=
  inferInstanceAs (SAObject k (m → n → R))

instance [Finite m] [Finite n] [TopologicalSpace R] [SASpace k R] : SASpace k (Matrix m n R) :=
  inferInstanceAs (SASpace k (m → n → R))

instance [Zero R] [Add R] [SAAdd k R] : SAAdd k (Matrix m n R) :=
  inferInstanceAs (SAAdd k (m → n → R))

instance [Neg R] [SANeg k R] : SANeg k (Matrix m n R) :=
  inferInstanceAs (SANeg k (m → n → R))

instance [SMul S R] [SASMul k S R] : SASMul k S (Matrix m n R) :=
  inferInstanceAs (SASMul k S (m → n → R))

@[sadef] lemma matrix_transpose (hf : SA k f) : SA k (fun x ↦ (f x)ᵀ) :=
  matrix_iff.mpr fun i j ↦ hf.matrix_app j i

@[sadef] lemma matrix_submatrix (hf : SA k f) (a : l → m) (b : p → n) :
    SA k (fun x ↦ (f x).submatrix a b) :=
  matrix_iff.mpr fun i j ↦ hf.matrix_app (a i) (b j)

@[sadef] lemma matrix_reindex (hf : SA k f) (a : m ≃ l) (b : n ≃ p) :
    SA k (fun x ↦ reindex a b (f x)) :=
  hf.matrix_submatrix _ _

@[sadef] lemma matrix_fromBlocks {g : X → Matrix m p R}
    {h : X → Matrix l n R} {i : X → Matrix l p R}
    (hf : SA k f) (hg : SA k g) (hh : SA k h) (hi : SA k i) :
    SA k (fun x ↦ fromBlocks (f x) (g x) (h x) (i x)) := by
  apply matrix_iff.mpr
  rintro (a|a) (b|b)
  · exact hf.matrix_app a b
  · exact hg.matrix_app a b
  · exact hh.matrix_app a b
  · exact hi.matrix_app a b

@[sadef] lemma matrix_diagonal [Zero R] [Add R] [SAAdd k R] [DecidableEq n]
    {g : X → n → R} (hg : SA k g) : SA k (fun x ↦ diagonal (g x)) := by
  apply matrix_iff.mpr
  intro i j
  by_cases h : i = j
  · subst j
    simpa using hg.app i
  · simp [h]; exact zero

@[sadef] lemma matrix_blockDiagonal' [Zero R] [Add R] [SAAdd k R] [DecidableEq m]
    {n' : m → Type*} {p' : m → Type*} {g : X → ∀ i, Matrix (n' i) (p' i) R}
    (hg : SA k g) : SA k (fun x ↦ blockDiagonal' (g x)) := by
  apply matrix_iff.mpr
  rintro ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j
  · subst j
    simpa using (hg.app i).matrix_app a b
  · simp_rw [blockDiagonal'_apply_ne _ _ _ h]
    exact zero

section Semiring
variable [Semiring R] [SAAdd k R] [SAMul k R]

@[sadef] lemma dot_product [Fintype n] {a b : X → n → R} (ha : SA k a) (hb : SA k b) :
    SA k (fun x ↦ a x ⬝ᵥ b x) :=
  sum fun i _ ↦ (ha.app i).mul (hb.app i)

@[sadef] lemma matrix_mul [Fintype n] {g : X → Matrix n p R} (hf : SA k f) (hg : SA k g) :
    SA k (fun x ↦ f x * g x) :=
  matrix_iff.mpr fun i j ↦ sum fun a _ ↦ (hf.matrix_app i a).mul (hg.matrix_app a j)

@[sadef] lemma matrix_mulVec [Fintype n] {g : X → n → R} (hf : SA k f) (hg : SA k g) :
    SA k (fun x ↦ f x *ᵥ g x) :=
  pi fun i ↦ sum fun a _ ↦ (hf.matrix_app i a).mul (hg.app a)

@[sadef] lemma matrix_one [DecidableEq n] :
    SA k (fun _ : X ↦ (1 : Matrix n n R)) :=
  matrix_diagonal (pi fun _ ↦ one)

instance [DecidableEq n] [Fintype n] : SAMul k (Matrix n n R) :=
  ⟨matrix_one, self.fst.matrix_mul self.snd⟩

omit [SAMul k R] in
@[sadef] lemma matrix_trace [Fintype n] {f : X → Matrix n n R} (hf : SA k f) :
    SA k (fun x ↦ (f x).trace) :=
  sum fun i _ ↦ hf.matrix_app i i

end Semiring

@[sadef] lemma matrix_kronecker [One R] [Mul R] [SAMul k R]
    {g : X → Matrix l p R} (hf : SA k f) (hg : SA k g) :
    SA k (fun x ↦ f x ⊗ₖ g x) :=
  matrix_iff.mpr fun i j ↦ (hf.matrix_app i.1 j.1).mul (hg.matrix_app i.2 j.2)

@[sadef] lemma matrix_det [CommRing R] [SAAdd k R] [SANeg k R] [SAMul k R]
    [Fintype n] [DecidableEq n] {f : X → Matrix n n R} (hf : SA k f) :
    SA k (fun x ↦ (f x).det) := by
  simp_rw [det_apply']
  exact sum fun σ _ ↦ (intCast _).mul (prod fun i _ ↦ hf.matrix_app _ _)

end Matrix

section Units

variable [Monoid R] {f : X → Rˣ}

lemma units_iff :
    SA k f ↔ SA k (fun x ↦ (f x).val) ∧ SA k (fun x ↦ (f x).inv) := by
  constructor
  · intro h
    have hp : SA k (fun x ↦ ((f x).val, (f x).inv)) :=
      by_coord.mpr fun {c} hc ↦ by_coord.mp h ⟨c, hc, rfl⟩
    exact ⟨hp.fst, hp.snd⟩
  · rintro ⟨hv,hi⟩
    apply by_coord.mpr
    rintro _ ⟨g,hg,rfl⟩
    exact by_coord.mp (hv.prod_mk hi) hg

@[sadef] lemma units_val (hf : SA k f) : SA k (fun x ↦ (f x).val) :=
  (units_iff.mp hf).1

@[sadef] lemma units_inv (hf : SA k f) : SA k (fun x ↦ (f x).inv) :=
  (units_iff.mp hf).2

@[sadef] lemma units_mk {f g : X → R} (hf : SA k f) (hg : SA k g)
    (h : ∀ x, f x * g x = 1) (h' : ∀ x, g x * f x = 1) :
    SA k (fun x ↦ (⟨f x, g x, h x, h' x⟩ : Rˣ)) :=
  units_iff.mpr ⟨hf,hg⟩

instance : SAInv k Rˣ :=
  ⟨units_iff.mpr ⟨self.units_inv, self.units_val⟩⟩

/-- Units identified with pairs satisfying the inverse equations. -/
@[expose]
def unitsEquiv (R : Type*) [Monoid R] :
    Rˣ ≃ { p : R × R // p.1 * p.2 = 1 ∧ p.2 * p.1 = 1 } where
  toFun u := ⟨(u.val, u.inv), u.val_inv, u.inv_val⟩
  invFun p := ⟨p.val.1, p.val.2, p.prop.1, p.prop.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [SACoord R] in
lemma unitsEquiv_continuous [TopologicalSpace R] : Continuous (unitsEquiv R) :=
  (Units.continuous_val.prodMk Units.continuous_coe_inv).subtype_mk _

omit [SACoord R] in
lemma unitsEquiv_continuous_symm [TopologicalSpace R] :
    Continuous (unitsEquiv R).symm :=
  Units.continuous_iff.mpr ⟨continuous_subtype_val.fst, continuous_subtype_val.snd⟩

lemma unitsEquiv_sa : SA k (unitsEquiv R) :=
  subtype_iff.mpr (self.units_val.prod_mk self.units_inv)

lemma unitsEquiv_sa_symm : SA k (unitsEquiv R).symm :=
  units_iff.mpr ⟨self.val.fst, self.val.snd⟩

variable [SAMul k R]

instance : SAMul k Rˣ :=
  ⟨units_iff.mpr ⟨one, one⟩,
    units_iff.mpr
      ⟨self.fst.units_val.mul self.snd.units_val,
        self.snd.units_inv.mul self.fst.units_inv⟩⟩

instance [SAObject k R] : SAObject k Rˣ :=
  .of_subtype _ (by sadef) (unitsEquiv R) unitsEquiv_sa unitsEquiv_sa_symm

instance [TopologicalSpace R] [SASpace k R] : SASpace k Rˣ := by
  have : SASpace k { p : R × R // p.1 * p.2 = 1 ∧ p.2 * p.1 = 1 } :=
    SASpace.subtype (by sadef)
  exact SASpace.of_homeomorph
    ⟨unitsEquiv R, unitsEquiv_continuous, unitsEquiv_continuous_symm⟩
    unitsEquiv_sa unitsEquiv_sa_symm

variable [SAObject k R]

lemma of_units_val (hf : SA k (fun x ↦ (f x).val)) : SA k f :=
  of_iff (fun x y ↦ (f x).val = y.val) (by sadef) fun _ _ ↦ Units.ext_iff

@[sadef] lemma isUnit {f : X → R} (hf : SA k f) : SA k (fun x ↦ IsUnit (f x)) := by
  simp_rw [isUnit_iff_exists]
  sadef

end Units

@[sadef] lemma ring_inverse [MonoidWithZero R] [Add R] [SAObject k R] [SAAdd k R] [SAMul k R]
    {f : X → R} (hf : SA k f) :
    SA k (fun x ↦ Ring.inverse (f x)) := by
  refine of_iff (fun x y ↦ (∃ u : Rˣ, u.val = f x ∧ y = u.inv) ∨
    (¬ IsUnit (f x) ∧ y = 0)) (by sadef) ?_
  intro x y
  constructor
  · rintro rfl
    by_cases h : IsUnit (f x)
    · exact Or.inl ⟨h.unit, rfl, Ring.inverse_unit h.unit⟩
    · exact Or.inr ⟨h, Ring.inverse_non_unit _ h⟩
  · rintro (⟨u,h,rfl⟩|⟨h,rfl⟩)
    · rw [← h]; exact Ring.inverse_unit u
    · exact Ring.inverse_non_unit _ h

instance {n : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [SAObject k R] [SAAdd k R] [SAMul k R] :
    SAInv k (Matrix n n R) where
  inv := self.ring_inverse.congr fun A ↦ (nonsing_inv_eq_ringInverse A).symm

end OAI.NumberTheory.Transcendence.Geo.SA
