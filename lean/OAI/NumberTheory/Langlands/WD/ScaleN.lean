module

public import OAI.NumberTheory.Langlands.WD.TwistChar

/-!
# Scaling monodromy
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable (A B : WD k W) (a b : k)

section
variable {A B}

def Hom.scale (f : A.Hom B) : (A.scale a).Hom (B.scale a) :=
  ⟨f.r, fun x => by
    change f (a • A.N x) = a • B.N (f x)
    rw [map_smul, map_N]⟩

@[simp] theorem Hom.scale_apply (f : A.Hom B) (x : A) : f.scale a x = f x := rfl

def Equiv.scale (e : A.Equiv B) : (A.scale a).Equiv (B.scale a) :=
  ⟨e.r, (e.toHom.scale a).map_N⟩

@[simp] theorem Equiv.scale_apply (e : A.Equiv B) (x : A) : e.scale a x = e x := rfl

theorem Iso.scale : A.Iso B → (A.scale a).Iso (B.scale a)
  | ⟨e⟩ => (e.scale a).iso

end

theorem eq_ofZero_of_N_eq_zero (h : A.N = 0) : A = ofZero A.r A.openKer :=
  ext_r rfl (heq_of_eq h)

theorem scale_zero : A.scale 0 = ofZero A.r A.openKer :=
  ext_r rfl (heq_of_eq (zero_smul k A.N))

@[simp] theorem scale_one : A.scale 1 = A :=
  ext_r rfl (heq_of_eq (one_smul k A.N))

@[simp] theorem scale_scale : (A.scale a).scale b = A.scale (b * a) :=
  ext_r rfl (heq_of_eq (mul_smul b a A.N).symm)

theorem scale_prod : (A.prod B).scale a = (A.scale a).prod (B.scale a) := rfl

theorem scale_pi {ι : Type} [Finite ι] (X : ι → WD k W) :
    (pi X).scale a = pi fun i => (X i).scale a := rfl

open scoped TensorProduct in
theorem scale_tensor :
    (A.tensor B).scale a = (A.scale a).tensor (B.scale a) := by
  refine ext_r rfl (heq_of_eq (TensorProduct.ext' fun x y => ?_))
  rw [N_scale, LinearMap.smul_apply, N_tensor_tmul, N_tensor_tmul, smul_add,
    N_scale, N_scale, LinearMap.smul_apply, LinearMap.smul_apply,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]

theorem scale_dual : A.dual.scale a = (A.scale a).dual := by
  refine ext_r rfl (heq_of_eq (LinearMap.ext fun z => dual_ext A fun x => ?_))
  change a • (- A.pair z (A.N x)) = - A.pair z (a • A.N x)
  rw [map_smul, smul_neg]

theorem scale_linHom : (A.linHom B).scale a = (A.scale a).linHom (B.scale a) := by
  refine ext_r rfl (heq_of_eq (LinearMap.ext fun f => LinearMap.ext fun x => ?_))
  change A →ₗ[k] B at f
  change a • (B.N (f x) - f (A.N x)) = a • B.N (f x) - f (a • A.N x)
  rw [map_smul, smul_sub]

/-! ### Zero monodromy -/

variable (X Y : FRep k W) (hx : X.OpenKer) (hy : Y.OpenKer)

theorem Iso.N_eq_zero_iff {A B : WD k W} (h : A.Iso B) : A.N = 0 ↔ B.N = 0 := by
  obtain ⟨e⟩ := h
  rw [← e.conj_N, map_eq_zero_iff _ e.toLinearEquiv.conj.injective]

@[simp] theorem iso_ofZero_iff : (ofZero X hx).Iso (ofZero Y hy) ↔ X.Iso Y :=
  ⟨Iso.r, fun ⟨e⟩ => ⟨⟨e, fun _ => map_zero e⟩⟩⟩

theorem iso_iff_of_N_eq_zero (hA : A.N = 0) (hB : B.N = 0) : A.Iso B ↔ A.r.Iso B.r := by
  rw [A.eq_ofZero_of_N_eq_zero hA, B.eq_ofZero_of_N_eq_zero hB]
  exact iso_ofZero_iff ..

@[simp] theorem scale_ofZero : (ofZero X hx).scale a = ofZero X hx :=
  ext_r rfl (heq_of_eq (smul_zero a))

@[simp] theorem zero_scale : (0 : WD k W).scale a = 0 := scale_ofZero ..

@[simp] theorem one_scale : (1 : WD k W).scale a = 1 := scale_ofZero ..

theorem prod_ofZero : (ofZero X hx).prod (ofZero Y hy) =
    ofZero (X.prod Y) (hx.prod hy) := rfl

theorem pi_ofZero {ι : Type} [Finite ι] (X : ι → FRep k W) (h : ∀ i, (X i).OpenKer) :
    (pi fun i => ofZero (X i) (h i)) = ofZero (FRep.pi X) (.pi h) := rfl

theorem tensor_ofZero :
    (ofZero X hx).tensor (ofZero Y hy) = ofZero (X.tensor Y) (hx.tensor hy) := by
  have h := scale_tensor (ofZero X hx) (ofZero Y hy) 0
  rw [scale_ofZero, scale_ofZero, scale_zero] at h
  exact h.symm

theorem dual_ofZero :
    (ofZero X hx).dual = ofZero X.dual hx.dual :=
  eq_ofZero_of_N_eq_zero _ (dual_N_eq_zero _ rfl)

/-- Embed a morphism as one on pairs with zero monodromy. -/
def homOfZero (f : X.Hom Y) : (ofZero X hx).Hom (ofZero Y hy) :=
  ⟨f, fun _ => map_zero f⟩

@[simp] theorem homOfZero_apply (f : X.Hom Y) (x : X) : homOfZero X Y hx hy f x = f x := rfl

end OAI.NumberTheory.Langlands.WD
