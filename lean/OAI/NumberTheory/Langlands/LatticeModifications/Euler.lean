module

public import OAI.NumberTheory.Langlands.AG.CohomologyEuler
public import OAI.NumberTheory.Langlands.AG.LinePic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Basic.Real.Basic

/-!
# Numerical intersections

Real-valued for convenience. Use the group algebra of Pic; a lift of the
first Chern class is the backward finite difference. Top intersections use
the Euler characteristic convention.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Euler

open AG QC

variable {k : Type} [Field k] {X Y Z : Space k}

abbrev R (X : Space k) := AddMonoidAlgebra ℝ (Pic X)

def e (x : Pic X) : R X := AddMonoidAlgebra.single x 1

def c (x : Pic X) : R X := 1 - e (-x)

def twistChi (M : QC X) : Pic X → ℝ :=
  Pic.lift (fun L => ↑(QC.tensor M L.sheaf).chi) fun _ _ i =>
    congrArg _ (chi_iso (QC.tensorIso (Iso.refl _) i))

def integrate (M : QC X) : R X →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (twistChi M)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

def deg (X : Space k) : R X →ₗ[ℝ] ℝ := integrate (QC.unit X)

def bc (f : X ⟶ Y) : R Y →ₐ[ℝ] R X :=
  AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ (Pic.pull f)

def I (X : Space k) : Ideal (R X) := Ideal.span (Set.range c)

lemma integrate_e (M : QC X) (L : Line X) :
    integrate M (e L.cls) = (M.tensor L.sheaf).chi := by
  change Finsupp.linearCombination _ _ (Finsupp.single L.cls 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

@[elab_as_elim]
lemma induction {P : R X → Prop} (a : R X) (line : ∀ L : Line X, P (e L.cls))
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (r : ℝ) a, P a → P (r • a)) : P a :=
  AddMonoidAlgebra.induction_on a (fun x => Pic.inductionOn x line) add smul

@[simp] lemma e_zero : e (0 : Pic X) = 1 := rfl

lemma e_add (x y : Pic X) : e (x+y) = e x * e y := by
  simp [e, AddMonoidAlgebra.single_mul_single]

@[simp] lemma bc_e (f : X ⟶ Y) (x : Pic Y) :
    bc f (e x) = e (Pic.pull f x) := by simp [bc, e]


@[simp] lemma bc_c (f : X ⟶ Y) (x : Pic Y) :
    bc f (c x) = c (Pic.pull f x) := by simp [c]

lemma bc_id (a : R X) : bc (𝟙 X) a = a := by
  induction a using induction with
  | line => simp only [bc_e, Pic.pull_id]
  | add _ _ h g => rw [map_add, h, g]
  | smul _ _ h => rw [map_smul, h]

lemma bc_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : R Z) :
    bc (f ≫ g) a = bc f (bc g a) := by
  induction a using induction with
  | line => simp only [bc_e, Pic.pull_comp]
  | add _ _ h i => simp only [map_add, h, i]
  | smul _ _ h => simp only [map_smul, h]

@[simp] lemma c_zero : c (0 : Pic X) = 0 := by simp [c]

lemma c_add (x y : Pic X) : c (x+y) = c x + c y - c x * c y := by
  rw [c, c, c, neg_add, e_add]
  ring

lemma c_mem (x : Pic X) : c x ∈ I X := Ideal.subset_span ⟨_,rfl⟩

lemma bc_mem_pow (f : X ⟶ Y) {a : R Y} {m : ℕ} (ha : a ∈ I Y ^ m) :
    bc f a ∈ I X ^ m := by
  suffices I Y ^ m ≤ Ideal.comap (bc f) (I X ^ m) from this ha
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  apply Ideal.pow_right_mono
  rw [Ideal.map_le_iff_le_comap, I, Ideal.span_le]
  rintro _ ⟨x,rfl⟩
  show bc f _ ∈ I X
  rw [bc_c]
  exact c_mem _


/-- Two elements of filtration ≥ n with same degree-n leading term. -/
structure Same (n : ℕ) (a b : R X) : Prop where
  left : a ∈ I X ^ n
  diff : a - b ∈ I X ^ (n+1)

namespace Same
variable {a b d e' : R X} {m n : ℕ}

lemma right (h : Same n a b) : b ∈ I X ^ n := by
  rw [← sub_sub_self a b]
  exact sub_mem h.left ((Ideal.pow_le_pow_right n.le_succ) h.diff)

lemma refl (h : a ∈ I X ^ n) : Same n a a := ⟨h, by simp⟩

lemma zero : Same n (0 : R X) 0 := refl (zero_mem _)

lemma symm (h : Same n a b) : Same n b a :=
  ⟨h.right, by rw [← neg_sub]; exact neg_mem h.diff⟩

lemma trans (h : Same n a b) (g : Same n b d) : Same n a d :=
  ⟨h.left, by rw [← sub_add_sub_cancel a b]; exact add_mem h.diff g.diff⟩

lemma add (h : Same n a b) (g : Same n d e') : Same n (a+d) (b+e') :=
  ⟨add_mem h.left g.left, by rw [add_sub_add_comm]; exact add_mem h.diff g.diff⟩

lemma mul (h : Same m a b) (g : Same n d e') : Same (m+n) (a*d) (b*e') := by
  constructor
  · rw [pow_add]
    exact Ideal.mul_mem_mul h.left g.left
  · rw [show a*d - b*e' = a*(d-e') + (a-b)*e' by ring]
    apply add_mem
    · rw [add_assoc, pow_add]
      exact Ideal.mul_mem_mul h.left g.diff
    · rw [add_right_comm, pow_add]
      exact Ideal.mul_mem_mul h.diff g.right

lemma smul (r : ℝ) (h : Same n a b) : Same n (r • a) (r • b) := by
  rw [Algebra.smul_def, Algebra.smul_def, ← zero_add n]
  exact mul (refl (by simp)) h

lemma pow (h : Same m a b) (n : ℕ) : Same (n*m) (a^n) (b^n) := by
  induction n with
  | zero => simp only [zero_mul, pow_zero]; exact refl (by simp)
  | succ n ih => rw [Nat.succ_mul, pow_succ, pow_succ]; exact ih.mul h

lemma pull (f : Y ⟶ X) (h : Same n a b) : Same n (bc f a) (bc f b) :=
  ⟨bc_mem_pow f h.left, by rw [← map_sub]; exact bc_mem_pow f h.diff⟩

end Same

lemma c_same (x : Pic X) : Same 1 (c x) (c x) :=
  Same.refl (by rw [pow_one]; exact c_mem _)

lemma c_same_add (x y : Pic X) : Same 1 (c (x+y)) (c x + c y) := by
  refine ⟨(c_same _).left, ?_⟩
  rw [c_add, sub_right_comm, sub_self, zero_sub]
  exact neg_mem ((c_same x).mul (c_same y)).left

lemma c_same_nsmul (n : ℕ) (x : Pic X) : Same 1 (c (n • x)) (n • c x) := by
  induction n with
  | zero => simp only [zero_smul, c_zero]; exact Same.zero
  | succ n ih =>
    simp only [succ_nsmul]
    exact (c_same_add ..).trans (ih.add (c_same x))

end OAI.NumberTheory.Langlands.LatticeModifications.Euler

