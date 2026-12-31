module

public import OAI.NumberTheory.Langlands.WD.Restrict
public import OAI.NumberTheory.Langlands.WD.ClassDefs
public import OAI.NumberTheory.Langlands.FRep.FRepClass

/-!
# Semiring of isomorphism classes

Parallels `FRep.Class`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (X Y : WD k W)
  (f : W' →* W) (hf : Compatible f)

@[simp] theorem cl_zero : (0 : WD k W).cl = 0 := rfl

@[simp] theorem cl_one : (1 : WD k W).cl = 1 := rfl

@[simp] theorem cl_prod : (X.prod Y).cl = X.cl + Y.cl :=
  (X.out_cl.symm.prod Y.out_cl.symm).cl

@[simp] theorem cl_tensor : (X.tensor Y).cl = X.cl * Y.cl :=
  (X.out_cl.symm.tensor Y.out_cl.symm).cl

@[simp] theorem cl_comp : (X.comp f hf).cl = X.cl.comp f hf :=
  (X.out_cl.symm.comp f hf).cl

@[simp] theorem cl_dual : X.dual.cl = X.cl.dual :=
  X.out_cl.symm.dual.cl

instance : CommSemiring (Class k W) where
  add_assoc x y z := by
    cases x; cases y; cases z
    simp only [← cl_prod]
    exact (prod_assoc ..).cl
  add_zero x := by
    cases x
    rw [← cl_zero, ← cl_prod]
    exact (prod_zero ..).cl
  zero_add x := by
    cases x
    rw [← cl_zero, ← cl_prod]
    exact (zero_prod ..).cl
  add_comm x y := by
    cases x; cases y
    rw [← cl_prod, ← cl_prod]
    exact (prod_comm ..).cl
  nsmul := nsmulRec
  mul_assoc x y z := by
    cases x; cases y; cases z
    simp only [← cl_tensor]
    exact (tensor_assoc ..).cl
  zero_mul x := by
    cases x
    rw [← cl_zero, ← cl_tensor]
    exact (zero_tensor ..).cl
  mul_zero x := by
    cases x
    rw [← cl_zero, ← cl_tensor]
    exact (tensor_zero ..).cl
  one_mul x := by
    cases x
    rw [← cl_one, ← cl_tensor]
    exact (one_tensor ..).cl
  mul_one x := by
    cases x
    rw [← cl_one, ← cl_tensor]
    exact (tensor_one ..).cl
  mul_comm x y := by
    cases x; cases y
    rw [← cl_tensor, ← cl_tensor]
    exact (tensor_comm ..).cl
  left_distrib x y z := by
    cases x; cases y; cases z
    simp only [← cl_prod, ← cl_tensor]
    exact (tensor_prod ..).cl
  right_distrib x y z := by
    cases x; cases y; cases z
    simp only [← cl_prod, ← cl_tensor]
    exact (prod_tensor ..).cl

@[simp] theorem cl_pi {ι : Type} [t : Fintype ι] (X : ι → WD k W) :
    (pi X).cl = ∑ i, (X i).cl := by
  suffices h : ∀ ι [Fintype ι], ∀ X : ι → WD k W, (pi X).cl = ∑ i, (X i).cl by exact h _ X
  apply Fintype.induction_empty_option
  · intro α β _ e ih X
    let := Fintype.ofEquiv β e.symm
    rw [(pi_reindex X e).cl, ih]
    exact e.sum_comp fun i => (X i).cl
  · intro X; simp [(pi_empty X).cl]
  · intro α _ ih X
    rw [(pi_option X).cl, cl_prod, ih, Fintype.sum_option]

@[simp] theorem cl_copies (n : ℕ) : (X.copies n).cl = n • X.cl := by simp [copies]

@[simp] theorem cl_linHom : (X.linHom Y).cl = X.cl.dual * Y.cl := by
  rw [← (dual_tensor_hom ..).cl, cl_tensor, cl_dual]

namespace Class

variable (x y : Class k W)

@[simp] theorem r_cl : X.cl.r = X.r.cl := X.out_cl.r.cl

@[simp] theorem r_zero : (0 : Class k W).r = 0 := r_cl 0

@[simp] theorem r_one : (1 : Class k W).r = 1 := r_cl 1

@[simp] theorem r_add : (x + y).r = x.r + y.r := by
  cases x; cases y; simp only [← cl_prod, r_cl, WD.r_prod, FRep.cl_prod]

@[simp] theorem r_mul : (x * y).r = x.r * y.r := by
  cases x; cases y; simp only [← cl_tensor, r_cl, WD.r_tensor, FRep.cl_tensor]

/-- Forget monodromy. -/
def rHom : Class k W →+* FRep.Class k W :=
  ⟨⟨⟨r, r_one⟩, r_mul⟩, r_zero, r_add⟩

@[simp] theorem rHom_apply : rHom x = x.r := rfl

@[simp] theorem r_dual : x.dual.r = x.r.dual := by
  cases x; simp only [← cl_dual, r_cl, WD.r_dual, FRep.cl_dual]

@[simp] theorem r_comp : (x.comp f hf).r = x.r.comp f := by
  cases x; simp only [← cl_comp, r_cl, WD.r_comp, FRep.cl_comp]

@[simp] theorem r_eq_zero : x.r = 0 ↔ x = 0 := by
  cases x
  rw [r_cl, ← cl_zero, ← FRep.cl_zero, cl_eq_iff, FRep.cl_eq_iff,
    iso_zero_iff, FRep.iso_zero_iff]

@[simp] theorem dual_zero : (0 : Class k W).dual = 0 := by
  rw [← cl_zero, ← cl_dual]
  exact WD.dual_zero.cl

@[simp] theorem dual_one : (1 : Class k W).dual = 1 := by
  rw [← cl_one, ← cl_dual]
  exact WD.dual_one.cl

@[simp] theorem dual_add : (x + y).dual = x.dual + y.dual := by
  cases x; cases y; simp only [← cl_prod, ← cl_dual]
  exact (dual_prod ..).cl

@[simp] theorem dual_mul : (x * y).dual = x.dual * y.dual := by
  cases x; cases y; simp only [← cl_tensor, ← cl_dual]
  exact (dual_tensor ..).cl

@[simp] theorem dual_dual : x.dual.dual = x := by
  cases x; simp only [← cl_dual]
  exact (WD.dual_dual ..).cl

def dualHom : Class k W →+* Class k W :=
  ⟨⟨⟨dual, dual_one⟩, dual_mul⟩, dual_zero, dual_add⟩

@[simp] theorem dualHom_apply : dualHom x = x.dual := rfl

@[simp] theorem comp_zero : (0 : Class k W).comp f hf = 0 := by
  rw [← cl_zero, ← cl_zero, ← cl_comp, WD.comp_zero]

@[simp] theorem comp_one : (1 : Class k W).comp f hf = 1 := by
  rw [← cl_one, ← cl_one, ← cl_comp, WD.comp_one]

@[simp] theorem comp_add : (x + y).comp f hf = x.comp f hf + y.comp f hf := by
  cases x; cases y; simp only [← cl_prod, ← cl_comp, WD.comp_prod]

@[simp] theorem comp_mul : (x * y).comp f hf = x.comp f hf * y.comp f hf := by
  cases x; cases y; simp only [← cl_tensor, ← cl_comp, WD.comp_tensor]

def compHom : Class k W →+* Class k W' :=
  ⟨⟨⟨fun x => x.comp f hf, comp_one _ _⟩, comp_mul _ _⟩, comp_zero _ _, comp_add _ _⟩

@[simp] theorem compHom_apply : compHom f hf x = x.comp f hf := rfl

theorem comp_dual : x.dual.comp f hf = (x.comp f hf).dual := by
  cases x; simp only [← cl_dual, ← cl_comp, WD.comp_dual]

@[simp] theorem comp_id : x.comp (.id W) Compatible.id = x := by
  cases x; simp only [← cl_comp, WD.comp_id]

theorem comp_comp {W'' : Type} [Group W''] [TopologicalSpace W''] [WeilDegree W'']
    (j : W'' →* W') (hj : Compatible j) :
    (x.comp f hf).comp j hj = x.comp (f.comp j) (hf.comp hj) := by
  cases x; simp only [← cl_comp, WD.comp_comp]

variable {ι : Type*} (s : Finset ι) (v : ι → Class k W)

@[simp] theorem r_sum : (∑ i ∈ s, v i).r = ∑ i ∈ s, (v i).r :=
  map_sum rHom v s

@[simp] theorem r_nsmul (n : ℕ) : (n • x).r = n • x.r :=
  map_nsmul rHom _ _

@[simp] theorem r_pow (n : ℕ) : (x ^ n).r = x.r ^ n :=
  map_pow rHom _ _

@[simp] theorem dual_sum : (∑ i ∈ s, v i).dual = ∑ i ∈ s, (v i).dual :=
  map_sum dualHom v s

@[simp] theorem dual_nsmul (n : ℕ) : (n • x).dual = n • x.dual :=
  map_nsmul dualHom _ _

@[simp] theorem dual_pow (n : ℕ) : (x ^ n).dual = x.dual ^ n :=
  map_pow dualHom _ _

@[simp] theorem comp_sum : (∑ i ∈ s, v i).comp f hf = ∑ i ∈ s, (v i).comp f hf :=
  map_sum (compHom f hf) v s

@[simp] theorem comp_nsmul (n : ℕ) : (n • x).comp f hf = n • x.comp f hf :=
  map_nsmul (compHom f hf) _ _

@[simp] theorem comp_pow (n : ℕ) : (x ^ n).comp f hf = x.comp f hf ^ n :=
  map_pow (compHom f hf) _ _

instance : NoZeroDivisors (Class k W) :=
  ⟨fun {a b} h => by simpa using (r_eq_zero (a * b)).mpr h⟩

instance : CharZero (Class k W) := by
  constructor
  intro a b h
  simpa only [map_natCast, Nat.cast_inj] using congrArg rHom h

end Class

theorem cl_twistChar (χ : W →* k) (hχ : IsOpen (χ.ker : Set W)) :
    (X.twistChar χ hχ).cl = X.cl * (line χ hχ).cl := by
  rw [← (X.tensor_line χ hχ).cl, cl_tensor]

theorem dual_pi {ι : Type} [Finite ι] (X : ι → WD k W) :
    (pi X).dual.Iso (pi fun i => (X i).dual) := by
  let := Fintype.ofFinite ι
  simp only [← cl_eq_iff, cl_dual, cl_pi, Class.dual_sum]

end OAI.NumberTheory.Langlands.WD
