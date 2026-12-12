module

public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS
public import OAI.NumberTheory.Transcendence.Geo.Cx.Kunneth
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Künneth on cells at one geometric fibre -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Cell

open Cx

/-- Field Künneth formula for Betti cohomology. -/
class KunB : Prop where
  kunneth {S : Scheme.{0}} (s : S.pt ℂ) (R : Type) [Field R] (X Y : Cell (SFT S)) :
    ((Betti.cross (SFT.anFunctor s) R).cell X Y).Kunneth R

variable {S : Scheme.{0}} (s : S.pt ℂ) (R : Type) [Field R]
  {i j n : ℤ} (X Y : Cell (SFT S))

abbrev grTensorB (n : ℤ) := GrTensor R (X.HB s R) (Y.HB s R) n

abbrev kunιB (h : i+j=n) :
    X.HB s R i ⊗[R] Y.HB s R j →ₗ[R] (X ⊗ Y).HB s R n :=
  TensorProduct.lift (crossB s R h)

lemma kunιB_tmul (h : i+j=n) (x : X.HB s R i) (y : Y.HB s R j) :
    kunιB s R X Y h (x ⊗ₜ[R] y) = crossB s R h x y :=
  TensorProduct.lift.tmul ..

variable [KunB]

def kunB (n : ℤ) : grTensorB s R X Y n ≃ₗ[R] (X ⊗ Y).HB s R n :=
  (KunB.kunneth s R X Y).equiv n

def kunπB (h : i+j=n) :
    (X ⊗ Y).HB s R n →ₗ[R] X.HB s R i ⊗[R] Y.HB s R j :=
  GrTensor.π R h ∘ₗ (kunB s R X Y n).symm.toLinearMap

variable {X Y}

@[simp] lemma kunB_mk (h : i+j=n) (x : X.HB s R i) (y : Y.HB s R j) :
    kunB s R X Y n (GrTensor.mk R h x y) = crossB s R h x y :=
  (KunB.kunneth s R X Y).equiv_mk h x y

@[simp] lemma kunB_symm_cross (h : i+j=n) (x : X.HB s R i) (y : Y.HB s R j) :
    (kunB s R X Y n).symm (crossB s R h x y) = GrTensor.mk R h x y :=
  (KunB.kunneth s R X Y).equiv_symm_H h x y

lemma kunB_ι (h : i+j=n) (z : X.HB s R i ⊗[R] Y.HB s R j) :
    kunB s R X Y n (GrTensor.ι R h z) = kunιB s R X Y h z :=
  Pairing.kunnethMap_ι (KunB.kunneth s R X Y).bilinear h z

lemma kunB_symm_kunιB (h : i+j=n) (z : X.HB s R i ⊗[R] Y.HB s R j) :
    (kunB s R X Y n).symm (kunιB s R X Y h z) = GrTensor.ι R h z :=
  (kunB s R X Y n).symm_apply_eq.mpr (kunB_ι s R h z).symm

lemma kunπB_kunιB (h : i+j=n) (z : X.HB s R i ⊗[R] Y.HB s R j) :
    kunπB s R X Y h (kunιB s R X Y h z) = z := by
  simp [kunπB, kunB_symm_kunιB]

lemma kunπB_kunιB_ne {a b} (h : i+j=n) (h' : a+b=n) (ne : i ≠ a)
    (z : X.HB s R a ⊗[R] Y.HB s R b) :
    kunπB s R X Y h (kunιB s R X Y h' z) = 0 := by
  simp [kunπB, kunB_symm_kunιB, GrTensor.π_ι_ne _ _ _ ne]

lemma kunπB_crossB (h : i+j=n) (x : X.HB s R i) (y : Y.HB s R j) :
    kunπB s R X Y h (crossB s R h x y) = x ⊗ₜ[R] y := by
  rw [← kunιB_tmul, kunπB_kunιB]

lemma kunπB_crossB_ne {a b} (h : i+j=n) (h' : a+b=n) (ne : i ≠ a)
    (x : X.HB s R a) (y : Y.HB s R b) :
    kunπB s R X Y h (crossB s R h' x y) = 0 := by
  rw [← kunιB_tmul, kunπB_kunιB_ne _ _ _ _ ne]

lemma kunπB_ext {z z' : (X ⊗ Y).HB s R n}
    (h : ∀ a b (e : a+b=n), kunπB s R X Y e z = kunπB s R X Y e z') : z = z' :=
  (kunB s R X Y n).symm.injective (GrTensor.ext R h)

lemma kunιB_kunπB_eq (h : i+j=n) (z : (X ⊗ Y).HB s R n)
    (hz : ∀ a b (e : a+b=n), a ≠ i → kunπB s R X Y e z = 0) :
    kunιB s R X Y h (kunπB s R X Y h z) = z := by
  refine kunπB_ext s R fun a b e => ?_
  by_cases hai : a = i
  · obtain rfl := hai
    obtain rfl : b = j := by omega
    rw [kunπB_kunιB]
  · rw [hz a b _ hai, kunπB_kunιB_ne _ _ _ _ hai]

variable (X Y)

lemma kunιB_injective (h : i+j=n) : Function.Injective (kunιB s R X Y h) :=
  (KunB.kunneth s R X Y).kunnethPiece_injective h

lemma kunιB_bijective (h : i+j=n)
    (van : ∀ a b, a+b=n → a ≠ i → Subsingleton (X.HB s R a ⊗[R] Y.HB s R b)) :
    Function.Bijective (kunιB s R X Y h) :=
  (KunB.kunneth s R X Y).kunnethPiece_bijective h van

lemma kunB_subsingleton
    (van : ∀ a b, a+b=n → Subsingleton (X.HB s R a ⊗[R] Y.HB s R b)) :
    Subsingleton ((X ⊗ Y).HB s R n) :=
  (KunB.kunneth s R X Y).vanish van

variable {X Y}

@[elab_as_elim] lemma crossB_induction
    {motive : (X ⊗ Y).HB s R n → Prop} (z : (X ⊗ Y).HB s R n)
    (zero : motive 0)
    (cross : ∀ a b (e : a+b=n) x y, motive (crossB s R e x y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) :
    motive z :=
  (KunB.kunneth s R X Y).induction_on z zero cross add

omit [KunB] in
lemma _root_.TensorProduct.tmul_eq_zero_of_field {K M N : Type*}
    [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (x : M) (y : N) : x ⊗ₜ[K] y = 0 ↔ x = 0 ∨ y = 0 := by
  refine ⟨fun h => or_iff_not_imp_left.mpr fun hx => ?_, by rintro (rfl|rfl) <;> simp⟩
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K hx
  simpa [hf] using congrArg (fun z => TensorProduct.lid K N (f.rTensor N z)) h

lemma crossB_eq_zero (h : i+j=n) (x : X.HB s R i) (y : Y.HB s R j) :
    crossB s R h x y = 0 ↔ x = 0 ∨ y = 0 := by
  rw [← kunιB_tmul,
    map_eq_zero_iff _ (kunιB_injective ..), TensorProduct.tmul_eq_zero_of_field]

variable {X' Y' : Cell (SFT S)} (f : X' ⟶ X) (g : Y' ⟶ Y)

lemma pullB_kunB (z : grTensorB s R X Y n) :
    pullB s R n (f ⊗ₘ g) (kunB s R X Y n z) =
      kunB s R X' Y' n
        (GrTensor.map (fun i => pullB s R i f) (fun j => pullB s R j g) n z) := by
  induction z using GrTensor.induction_on with
  | zero => simp
  | mk =>
    rw [kunB_mk, GrTensor.map_mk, kunB_mk]
    exact pullS_crossS ..
  | add => simp_all

omit [KunB] in
lemma pullB_kunιB (h : i+j=n) (z : X.HB s R i ⊗[R] Y.HB s R j) :
    pullB s R n (f ⊗ₘ g) (kunιB s R X Y h z) =
      kunιB s R X' Y' h (TensorProduct.map (pullB s R i f) (pullB s R j g) z) := by
  induction z with
  | tmul =>
    rw [kunιB_tmul, TensorProduct.map_tmul, kunιB_tmul]
    exact pullS_crossS ..
  | add => simp_all

lemma kunπB_pullB (h : i+j=n) (z : (X ⊗ Y).HB s R n) :
    kunπB s R X' Y' h (pullB s R n (f ⊗ₘ g) z) =
      TensorProduct.map (pullB s R i f) (pullB s R j g) (kunπB s R X Y h z) := by
  obtain ⟨z,rfl⟩ := (kunB s R X Y n).surjective z
  simp [pullB_kunB, kunπB]

lemma pullB_tensorHom_injective (hf : ∀ i, Function.Injective (pullB s R i f))
    (hg : ∀ j, Function.Injective (pullB s R j g)) (n : ℤ) :
    Function.Injective (pullB s R n (f ⊗ₘ g)) := by
  intro x y h
  refine kunπB_ext s R fun i j e => ?_
  apply TensorProduct.map_injective_of_flat_flat _ _ (hf i) (hg j)
  rw [← kunπB_pullB, ← kunπB_pullB, h]

lemma pullB_tensorHom_surjective (hf : ∀ i, Function.Surjective (pullB s R i f))
    (hg : ∀ j, Function.Surjective (pullB s R j g)) (n : ℤ) :
    Function.Surjective (pullB s R n (f ⊗ₘ g)) := by
  intro z
  induction z using crossB_induction with
  | zero => exact ⟨0, map_zero _⟩
  | cross i j e x y =>
    obtain ⟨x,rfl⟩ := hf i x
    obtain ⟨y,rfl⟩ := hg j y
    exact ⟨crossB s R e x y, pullS_crossS ..⟩
  | add _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x+y, map_add ..⟩

lemma pullB_tensorHom_bijective (hf : ∀ i, Function.Bijective (pullB s R i f))
    (hg : ∀ j, Function.Bijective (pullB s R j g)) (n : ℤ) :
    Function.Bijective (pullB s R n (f ⊗ₘ g)) :=
  ⟨pullB_tensorHom_injective s R f g (fun i => (hf i).1) (fun i => (hg i).1) n,
   pullB_tensorHom_surjective s R f g (fun i => (hf i).2) (fun i => (hg i).2) n⟩

open Module

variable {I J : ℤ → Type*}
  (a : ∀ i, Basis (I i) R (X.HB s R i)) (b : ∀ j, Basis (J j) R (Y.HB s R j))

def kunBasis (a : ∀ i, Basis (I i) R (X.HB s R i))
    (b : ∀ j, Basis (J j) R (Y.HB s R j)) (n : ℤ) :
    Basis (Σ i, I i × J (n-i)) R ((X ⊗ Y).HB s R n) :=
  (KunB.kunneth s R X Y).basis a b n

lemma kunBasis_apply (n i : ℤ) (x : I i) (y : J (n-i)) :
    kunBasis s R a b n ⟨i,x,y⟩ = crossB s R (by omega) (a i x) (b (n-i) y) :=
  (KunB.kunneth s R X Y).basis_apply ..

lemma kunBasis_repr (n : ℤ) (z) (i : ℤ) (p : I i × J (n-i)) :
    (kunBasis s R a b n).repr z ⟨i,p⟩ =
      ((a i).tensorProduct (b (n-i))).repr (kunπB s R X Y (by omega) z) p := rfl

end OAI.NumberTheory.Transcendence.Cell
