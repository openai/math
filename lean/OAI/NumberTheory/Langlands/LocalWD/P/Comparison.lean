module

public import OAI.NumberTheory.Langlands.LocalWDDefs
public import OAI.NumberTheory.Langlands.LocalWD.Comparison
public import OAI.NumberTheory.Langlands.RingModel
public import OAI.ArithmeticGeometry.Langlands.PClosure
public import OAI.NumberTheory.Langlands.AbsoluteIndices

/-!
# Semistable WD comparison ring

Assume rigidity (constant description on potential invariants).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWD.P

open Topology Filter
open scoped TensorProduct

set_option autoImplicit false

variable [PeriodRings] (p : ℕ) [Fact p.Prime]

abbrev A := QpBar p ⊗[ℚ_[p]] BSt p

def gal (g : Gp p) : A p ≃ₐ[QpBar p] A p :=
  Algebra.TensorProduct.congr .refl (MulSemiringAction.toAlgEquiv ℚ_[p] (BSt p) g)

def phi : A p ≃ₐ[QpBar p] A p :=
  Algebra.TensorProduct.congr .refl (BSt.phi p)

def eps : A p →ₐ[QpBar p] BdR p :=
  Algebra.TensorProduct.lift (Algebra.ofId ..) (IsScalarTower.toAlgHom ..)
    (fun _ _ => .all ..)

def d [PeriodRingModel] : Derivation (QpBar p) (A p) (A p) where
  toLinearMap := (BSt.N p).baseChange (QpBar p)
  map_one_eq_zero' := by
    rw [Algebra.TensorProduct.one_def, LinearMap.baseChange_tmul,
      ← map_one (algebraMap (BCris p) (BSt p)), BSt.N_cris,
      TensorProduct.tmul_zero]
  leibniz' x y := by
    simp only [smul_eq_mul]
    induction x using TensorProduct.inductionOn with
    | add x x' h h' =>
        rw [add_mul, map_add, h, h', map_add, add_mul, mul_add, add_add_add_comm]
    | tmul a x =>
      induction y using TensorProduct.inductionOn with
      | add y y' h h' =>
          rw [mul_add, map_add, h, h', map_add, mul_add, add_mul, add_add_add_comm]
      | tmul b y =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul]
        rw [BSt.N_mul, TensorProduct.tmul_add, add_comm, mul_comm b, mul_comm y]

variable {p} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  (j : ClosureHom ℚ_[p] K)

def adeg (w : LocalWeil K) : ℤ := WeilDegree.deg w * absResDegree K

def ws (w : LocalWeil K) : A p ≃ₐ[QpBar p] A p :=
  gal p (j.galMap (LocalWeil.toGalois K w)) * phi p ^ (- adeg w)

variable [PeriodRingModel]

def Rigid : Prop :=
  ∀ x : A p, (∀ᶠ g in 𝓝 1, gal p (j.galMap g) x = x) →
    d p x = 0 ∧ (∀ w, ws j w x = x) ∧
      ∃ y : QpBar p, algebraMap _ (BdR p) y = eps p x

def comparison (h : Rigid j) :
    Comparison (QpBar p) (AbsGal K) (LocalWeil K) (A p) where
  J := AbsGal K
  small := 𝓝 1
  τ := id
  t g := (gal p (j.galMap g)).toAlgHom
  π := LocalWeil.toGalois K
  s w := (ws j w).toAlgHom
  d := d p
  L := BdR p
  eps := eps p
  rigidity := h

end OAI.NumberTheory.Langlands.LocalWD.P
