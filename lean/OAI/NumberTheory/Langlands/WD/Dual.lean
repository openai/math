module

public import OAI.NumberTheory.Langlands.WD.Tensor

/-!
# Dual and internal Hom
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (A B C D : WD k W)

open scoped TensorProduct

/-- Evaluation pairing. -/
abbrev pair : A.dual →ₗ[k] A →ₗ[k] k := A.r.pair

theorem pair_N (a : A.dual) (x : A) : A.pair (A.dual.N a) x = - A.pair a (A.N x) := rfl

theorem dual_ext {a b : A.dual} (h : ∀ x, A.pair a x = A.pair b x) : a = b :=
  LinearMap.ext h

section

variable {A B}

def Hom.dualMap (f : A.Hom B) : B.dual.Hom A.dual :=
  ⟨f.r.dualMap, fun a => dual_ext A fun x => by
    change - B.pair a (B.N (f x)) = - B.pair a (f (A.N x))
    rw [map_N]⟩

@[simp] theorem Hom.dualMap_apply (f : A.Hom B) (a : B.dual) (x : A) :
    A.pair (f.dualMap a) x = B.pair a (f x) := rfl

def Equiv.dualMap (e : A.Equiv B) : B.dual.Equiv A.dual :=
  ⟨e.r.dualMap, e.toHom.dualMap.map_N⟩

@[simp] theorem Equiv.dualMap_apply (e : A.Equiv B) (a : B.dual) (x : A) :
    A.pair (e.dualMap a) x = B.pair a (e x) := rfl

theorem Iso.dual : A.Iso B → A.dual.Iso B.dual
  | ⟨e⟩ => e.dualMap.symm.iso

end

def bidual : A.Equiv A.dual.dual :=
  ⟨A.r.bidual, fun x => dual_ext _ fun a => (neg_neg (A.pair a (A.N x))).symm⟩

@[simp] theorem bidual_apply (x : A) (a : A.dual) :
    A.dual.pair (A.bidual x) a = A.pair a x := rfl

theorem dual_dual : A.dual.dual.Iso A := A.bidual.symm.iso

theorem dual_zero : (0 : WD k W).dual.Iso 0 := by simp

theorem dual_N_eq_zero (h : A.N = 0) : A.dual.N = 0 := by
  apply LinearMap.ext
  intro a
  refine dual_ext A fun x => ?_
  rw [pair_N, h, LinearMap.zero_apply, map_zero, neg_zero]
  rfl

theorem dual_one : (1 : WD k W).dual.Iso 1 := by
  obtain ⟨e⟩ := FRep.dual_one (k := k) (G := W)
  refine ⟨⟨e, ?_⟩⟩
  intro x
  rw [dual_N_eq_zero _ N_one, N_one, LinearMap.zero_apply, map_zero]
  rfl

theorem dual_prod : (A.prod B).dual.Iso (A.dual.prod B.dual) := by
  let f := (A.inl B).dualMap.prod (A.inr B).dualMap
  apply f.iso (f.bijective_of_injective _ (by simp))
  intro a b h
  have h₁ (x : A) : (A.prod B).pair a (x, 0) = (A.prod B).pair b (x, 0) :=
    congrArg (fun z => A.pair z.1 x) h
  have h₂ (y : B) : (A.prod B).pair a (0, y) = (A.prod B).pair b (0, y) :=
    congrArg (fun z => B.pair z.2 y) h
  apply dual_ext
  rintro ⟨x, y⟩
  have : (x, y) = (x, 0) + (0, y) := by simp
  rw [this, map_add, map_add, h₁, h₂]

def dualDistrib : (A.dual.tensor B.dual).Equiv (A.tensor B).dual :=
  let d := A.r.dualDistrib B.r
  have hd (a : A.dual) (b : B.dual) (x : A) (y : B) :
      (A.tensor B).pair (d (a ⊗ₜ[k] b)) (x ⊗ₜ[k] y) = A.pair a x * B.pair b y :=
    A.r.dualDistrib_apply B.r a b x y
  equivOfTensor _ _ _ d fun a b => by
    refine TensorProduct.ext' fun x y => ?_
    change (A.tensor B).pair (d (A.dual.N a ⊗ₜ[k] b)) (x ⊗ₜ[k] y) +
      (A.tensor B).pair (d (a ⊗ₜ[k] B.dual.N b)) (x ⊗ₜ[k] y) =
      - (A.tensor B).pair (d (a ⊗ₜ[k] b)) ((A.tensor B).N (x ⊗ₜ[k] y))
    rw [N_tensor_tmul, map_add, hd, hd, hd, hd, pair_N, pair_N, neg_mul, mul_neg, neg_add]

theorem dualDistrib_apply (a : A.dual) (b : B.dual) (x : A) (y : B) :
    (A.tensor B).pair (A.dualDistrib B (a ⊗ₜ[k] b)) (x ⊗ₜ[k] y) =
      A.pair a x * B.pair b y :=
  A.r.dualDistrib_apply B.r a b x y

theorem dual_tensor : (A.tensor B).dual.Iso (A.dual.tensor B.dual) :=
  (A.dualDistrib B).symm.iso

/-! ### Internal Hom -/

/-- Evaluation on a vector. -/
abbrev eval : (A.linHom B) →ₗ[k] A →ₗ[k] B := .id

theorem eval_N (f : A.linHom B) (x : A) :
    A.eval B ((A.linHom B).N f) x = B.N (A.eval B f x) - A.eval B f (A.N x) := rfl

def dualTensorHom : (A.dual.tensor B).Equiv (A.linHom B) :=
  equivOfTensor _ _ _ (Representation.Equiv.dualTensorHom A.r.ρ B.r.ρ)
    fun a b => LinearMap.ext fun x => by
      change (- A.pair a (A.N x)) • b + A.pair a x • B.N b =
        B.N (A.pair a x • b) - A.pair a (A.N x) • b
      rw [map_smul, neg_smul, sub_eq_add_neg, add_comm]

theorem dualTensorHom_apply (a : A.dual) (b : B) (x : A) :
    A.eval B (A.dualTensorHom B (a ⊗ₜ[k] b)) x = A.pair a x • b := rfl

theorem dual_tensor_hom : (A.dual.tensor B).Iso (A.linHom B) :=
  (A.dualTensorHom B).iso

theorem Iso.linHom {A B C D : WD k W} (h : A.Iso B) (i : C.Iso D) :
    (A.linHom C).Iso (B.linHom D) :=
  (dual_tensor_hom ..).symm.trans ((h.dual.tensor i).trans (dual_tensor_hom ..))

end OAI.NumberTheory.Langlands.WD
