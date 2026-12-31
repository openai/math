module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Triple
public import Mathlib.Analysis.Matrix.Normed

/-!
# Triple is linear in the coordinates (x, x⁻¹, 1)

Over each local field this gives both a closed embedding and a growth bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Matrix Topology
open scoped Matrix.Norms.Operator

namespace FieldSetup

open Rep

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

abbrev BoxMat (R : Type) := Matrix (Fin S.n) (Fin S.n) R
abbrev Crate (R : Type) := (S.BoxMat R × S.BoxMat R) × S.BoxMat R

variable {R k : Type} [NormedCommRing R] [NontriviallyNormedField k] [NormedAlgebra k R]
  (c : R →ₐ[k] Matrix (BI F) (BI F) k)

def regLin : S.BoxMat R →ₗ[k] Matrix S.IdStd S.IdStd k where
  __ := S.reg c.toRingHom
  map_smul' r x := Matrix.ext fun i j =>
    congrArg (fun d => d i.2 j.2) (map_smul c r (x i.1 j.1))

def pick : Part → (S.Crate R →ₗ[k] S.BoxMat R)
  | .std => LinearMap.fst _ _ _ ∘ₗ LinearMap.fst _ _ _
  | .dual => Matrix.transposeLinearEquiv _ _ _ _ |>.toLinearMap |>.comp
      (LinearMap.snd _ _ _ ∘ₗ LinearMap.fst _ _ _)
  | .triv | .extra => LinearMap.snd _ _ _

def linearTriple : S.Crate R →ₗ[k] Matrix S.Main S.Main k where
  toFun x := of fun i j =>
    if i.1 = j.1 then S.regLin c (S.pick (k := k) i.1 x) i.2 j.2 else 0
  map_add' x y := Matrix.ext fun i j => by by_cases h : i.1 = j.1 <;> simp [h]
  map_smul' r x := Matrix.ext fun i j => by by_cases h : i.1 = j.1 <;> simp [h]

lemma linearTriple_diag (a) (x) (i j) :
    S.linearTriple c x (a,i) (a,j) = S.regLin c (S.pick (k := k) a x) i j :=
  ite_eq_left rfl

lemma linearTriple_injective (hc : Function.Injective c) :
    Function.Injective (S.linearTriple c) := by
  intro x y h
  have e (a) : S.pick (k := k) a x = S.pick (k := k) a y := by
    have hi : Function.Injective (S.regLin c) := S.reg_injective c.toRingHom hc
    exact hi (Matrix.ext fun i j => by rw [← linearTriple_diag, ← linearTriple_diag, h])
  exact Prod.ext (Prod.ext (e .std) (transpose_injective (e .dual))) (e .triv)

lemma linear_triple (g) :
    (S.triple c.toRingHom g).val = S.linearTriple c ((g.val, (g⁻¹).val), 1) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [triple_apply]
  cases a <;> rfl

lemma closed_triple [FiniteDimensional k R] [CompleteSpace k] (hc : Function.Injective c) :
    IsClosedEmbedding (fun g => (S.triple c.toRingHom g).val) := by
  have h : IsClosedEmbedding (fun g : MGL S.n R => (g.val, (g⁻¹).val)) :=
    (IsClosedEmbedding.id.prodMap MulOpposite.opHomeomorph.symm.isClosedEmbedding).comp
      Units.isClosedEmbedding_embedProduct
  have h' : IsClosedEmbedding (fun x : S.BoxMat R × S.BoxMat R => (x, (1 : S.BoxMat R))) :=
    Function.LeftInverse.isClosedEmbedding (fun _ => rfl) continuous_fst (by fun_prop)
  simp_rw [linear_triple]
  exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr
    (S.linearTriple_injective c hc))).comp (h'.comp h)

end FieldSetup

/-! Switching the product of local GLs with GL of a product. -/
namespace Rep
variable {ι : Type} {L : ι → Type} [∀ i, CommRing (L i)] (n : ℕ)

def weaveCore (g : Π i, MGL n (L i)) : MGL n (Π i, L i) where
  val := of fun a b i => (g i).val a b
  inv := of fun a b i => ((g i)⁻¹).val a b
  val_inv := by
    ext a b i
    simpa [Matrix.mul_apply, Matrix.one_apply, ite_apply] using
      congrArg (fun d => d a b) (g i).val_inv
  inv_val := by
    ext a b i
    simpa [Matrix.mul_apply, Matrix.one_apply, ite_apply] using
      congrArg (fun d => d a b) (g i).inv_val

variable [∀ i, TopologicalSpace (L i)]

def weave : (Π i, MGL n (L i)) ≃ₜ MGL n (Π i, L i) where
  toFun := weaveCore n
  invFun g i := GeneralLinearGroup.map (Pi.evalRingHom L i) g
  left_inv _ := funext fun _ => Units.ext (Matrix.ext fun _ _ => rfl)
  right_inv _ := Units.ext (Matrix.ext fun _ _ => rfl)
  continuous_toFun := by
    refine Units.continuous_iff.mpr
      ⟨continuous_matrix fun a b => continuous_pi fun i => ?_,
       continuous_matrix fun a b => continuous_pi fun i => ?_⟩
    · change Continuous (fun g : Π i, MGL n (L i) => (g i).val a b)
      fun_prop
    · change Continuous (fun g : Π i, MGL n (L i) => ((g i)⁻¹).val a b)
      fun_prop
  continuous_invFun := by
    refine continuous_pi fun i => Units.continuous_iff.mpr
      ⟨continuous_matrix fun a b => ?_, continuous_matrix fun a b => ?_⟩
    · change Continuous (fun g : MGL n (Π i, L i) => g.val a b i)
      fun_prop
    · change Continuous (fun g : MGL n (Π i, L i) => (g⁻¹).val a b i)
      fun_prop

end Rep
end OAI.NumberTheory.Langlands.LatticeModifications
