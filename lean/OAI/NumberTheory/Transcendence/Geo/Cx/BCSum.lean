module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Sum
public import OAI.NumberTheory.Transcendence.Geo.Cx.HomScalar
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Cohomological base change

`f.HBC σ` means a semilinear map inducing an isomorphism on cohomology
after (underived) base change. When extending along a free algebra we have
a criterion via direct sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* S} {τ : S →+* T}
  {X : Cx} {Y : Cx} {Z : Cx}

namespace Hom

structure HBC (f : X ⟶ₖ Y) (σ : R →+* S) [X.Scalar R] [Y.Scalar S] : Prop where
  semi : f.Semilinear σ
  isBC (n : ℤ) : IsBC σ (f.H n)


variable [X.Scalar R] [Y.Scalar S] [Z.Scalar T]
    {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}

lemma HBC.comp (hg : g.HBC τ) (hf : f.HBC σ) :
    (g.comp f).HBC (τ.comp σ) where
  semi := by
    have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
    exact hg.semi.comp hf.semi
  isBC n := by
    rw [comp_H]
    exact (hg.isBC n).comp (hf.isBC n)

lemma HBC.of_comp (hf : f.HBC σ) (hg : g.Semilinear τ)
    (h : (g.comp f).HBC (τ.comp σ)) : g.HBC τ where
  semi := hg
  isBC n := by
    have k := h.isBC n
    rw [comp_H] at k
    exact (hf.isBC n).of_comp (g.HSemilinear hg n) k

lemma HBC.qiso (h : f.HBC σ) (hσ : Function.Bijective σ) : f.Qiso :=
  fun n => (h.isBC n).bijective hσ

lemma Qiso.hbc (h : f.Qiso) (hf : f.Semilinear σ) (hσ : Function.Surjective σ) :
    f.HBC σ :=
  ⟨hf,fun n => IsBC.of_bijective (f.HSemilinear hf n) hσ (h n)⟩

omit [Y.Scalar S] in
lemma Qiso.hbc_id [Y.Scalar R] (h : f.Qiso) (hf : f.Linear R) :
    f.HBC (RingHom.id R) :=
  h.hbc hf Function.surjective_id


variable {I : Type*}

/-- Additive comparison on a family of scalars. -/
def expand (f : X ⟶ₖ Y) (b : I → S) : (sum fun _ : I => X) ⟶ₖ Y :=
  sum.desc fun i => b i • f

lemma expand_ι (b : I → S) (i) :
    (f.expand b).comp (sum.ι _ i) = b i • f :=
  sum.desc_ι _ _

lemma expand_ι_H (b : I → S) (i n x) :
    (f.expand b).H n ((sum.ι _ i).H n x) = b i • f.H n x := by
  rw [← AddMonoidHom.comp_apply, ← comp_H, expand_ι, smul_H]
  rfl

lemma expand_square {X' : Cx} {Y' : Cx} [Y'.Scalar S]
    {f' : X' ⟶ₖ Y'} {g : X ⟶ₖ X'} {k : Y ⟶ₖ Y'}
    (sq : k.comp f = f'.comp g) (hk : k.Linear S) (b : I → S) :
    k.comp (f.expand b) = (f'.expand b).comp (sum.map fun _ => g) := by
  apply sum.hom_ext
  intro i
  rw [comp_assoc, expand_ι, hk.comp_smul, sq]
  conv_rhs => rw [comp_assoc,sum.map_ι, ← comp_assoc,expand_ι]
  rfl

open scoped TensorProduct Classical

variable [Algebra R S] (b : Module.Basis I R S)

def expandEquiv (X : Cx) [X.Scalar R] (n : ℤ) :
    (sum fun _ : I => X).H n ≃+ S ⊗[R] X.H n :=
  (sum.HEquiv _ n).trans
    (((TensorProduct.equivFinsuppOfBasisLeft b).trans
      (finsuppLequivDFinsupp R)).symm.toAddEquiv)

lemma expandEquiv_ι (i : I) (n) (x : X.H n) :
    expandEquiv b X n ((sum.ι _ i).H n x) = b i ⊗ₜ[R] x := by
  simp [expandEquiv, sum.HEquiv_ι]

lemma isBC_iff_expand (hf : f.Semilinear (algebraMap R S)) (n) :
    IsBC (algebraMap R S) (f.H n) ↔ Function.Bijective ((f.expand b).H n) := by
  let F := f.HSemilinear hf n
  let L := (IsBC.tensor R S (X.H n)).lift F
  refine ((IsBC.tensor R S (X.H n)).iff_lift_bijective F).trans ?_
  have h : (fun y => L (expandEquiv b X n y)) = ⇑((f.expand b).H n) := by
    funext y
    induction y using sum.H_induction with
    | zero => simp
    | add _ _ h h' => rw [map_add,map_add,map_add,h,h']
    | incl i x =>
      have e : L (1 ⊗ₜ[R] x) = f.H n x := (IsBC.tensor ..).lift_apply F x
      rw [expandEquiv_ι, expand_ι_H, ← e, ← map_smul,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [← h]
  exact ((expandEquiv b X n).bijective.of_comp_iff L).symm

lemma hbc_iff_expand (hf : f.Semilinear (algebraMap R S)) :
    f.HBC (algebraMap R S) ↔ (f.expand b).Qiso :=
  ⟨fun h n => (isBC_iff_expand b hf n).mp (h.isBC n),
   fun h => ⟨hf,fun n => (isBC_iff_expand b hf n).mpr (h n)⟩⟩

end Hom

open CategoryTheory

variable {C : Type*} [Category* C] {P : C ⥤ Cx} {Q : C ⥤ Cx} {U : C ⥤ Cx}

namespace NatX

def HBC (a : NatX P Q) (σ : R →+* S) [ScalarF R P] [ScalarF S Q] : Prop :=
  ∀ i, (a.app i).HBC σ

variable [ScalarF R P] [ScalarF S Q] [ScalarF T U] {a : NatX P Q} {b : NatX Q U}

lemma HBC.semi (h : a.HBC σ) : a.Semilinear σ := fun i => (h i).semi

lemma HBC.comp (hb : b.HBC τ) (ha : a.HBC σ) :
    (b.comp a).HBC (τ.comp σ) :=
  fun i => (hb i).comp (ha i)

def expand {I : Type*} (a : NatX P Q) (b : I → S) :
    NatX (sumF fun _ : I => P) Q where
  app i := (a.app i).expand b
  naturality f := Hom.expand_square (a.naturality f) (linear_map Q f) b

lemma expand_app {I : Type*} (a : NatX P Q) (b : I → S) (i) :
    (a.expand b).app i = (a.app i).expand b := rfl

lemma hbc_iff_expand [Algebra R S] {I : Type*} (b : Module.Basis I R S)
    (ha : a.Semilinear (algebraMap R S)) :
    a.HBC (algebraMap R S) ↔ (a.expand b).Qiso :=
  forall_congr' fun i => Hom.hbc_iff_expand b (ha i)

end NatX
end OAI.NumberTheory.Transcendence.Cx
