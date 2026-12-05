module

public import OAI.Yamabe.Degree.AbsoluteCount
import OAI.Yamabe.Degree.SignedDegree
import OAI.Yamabe.Degree.IsomorphismInvariance
import Mathlib.Analysis.Calculus.FDeriv.Equiv

namespace OAI

/-!
# Optional degree in families and under target isomorphisms
-/

public section
noncomputable section

set_option autoImplicit false

namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds
open Set Filter Topology
open scoped ContDiff

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]

variable {a : AffineAction G X} {b : SmoothRepresentation G Y} {i : ℤ} {f : X → Y} {K : Set X}
variable {Y' : Type} [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
variable {b' : SmoothRepresentation G Y'} {f' : X → Y'}

section

omit [CompleteSpace Y] [CompleteSpace Y'] in
private theorem good (h : b.CompactDerivative)
    (e : Y ≃L[ℝ] Y') (he : ∀ g y, e (b.lin g y) = b'.lin g (e y)) :
    b'.CompactDerivative := by
  intro y'
  obtain ⟨y, rfl⟩ := e.surjective y'
  have : (fun ξ => b'.lin (Lie.exp G ξ) (e y)) = e ∘ fun ξ => b.lin (Lie.exp G ξ) y :=
    funext fun _ => (he _ _).symm
  rw [SmoothRepresentation.d, this, e.comp_fderiv]
  exact (h y).continuous_comp e.continuous

private def iso (a : AffineAction G X)
    (e : Y ≃L[ℝ] Y') (he : ∀ g y, e (b.lin g y) = b'.lin g (e y))
    (hf : ∀ x, e (f x) = f' x) :
    EquationIso a b f a b' f' where
  groupHom := .id _
  inverseHom := .id _
  left_inv _ := rfl
  right_inv _ := rfl
  domainEquiv := .refl ℝ X
  targetEquiv := e
  map_action _ _ := rfl
  map_representation := he
  map_f := hf

theorem FredholmEquation.post (h : FredholmEquation a b f i)
    (e : Y ≃L[ℝ] Y') (he : ∀ g y, e (b.lin g y) = b'.lin g (e y))
    (hf : ∀ x, e (f x) = f' x) :
    FredholmEquation a b' f' i :=
  ((iso a e he hf).global_iff h.aGood h.aGood h.bGood (good h.bGood e he)).mp h

theorem positive_post (h : FredholmEquation a b f i)
    (e : Y ≃L[ℝ] Y') (he : ∀ g y, e (b.lin g y) = b'.lin g (e y))
    (hf : ∀ x, e (f x) = f' x) (g : G) :
    PreservesOrientation a b f g ↔ PreservesOrientation a b' f' g :=
  (iso a e he hf).positive_iff h (FredholmEquation.post h e he hf) g

theorem absDegree?_post (h : FredholmEquation a b f i) (hk : IsolatedLocus a f K)
    (e : Y ≃L[ℝ] Y') (he : ∀ g y, e (b.lin g y) = b'.lin g (e y))
    (hf : ∀ x, e (f x) = f' x) :
    absDegree? a b f K = absDegree? a b' f' K := by
  let t := iso a e he hf
  have h' := FredholmEquation.post h e he hf
  have hg : FredholmEquation a b f 0 ↔ FredholmEquation a b' f' 0 :=
    t.global_iff h.aGood h.aGood h.bGood h'.bGood
  unfold absDegree?
  rw [← hg, ← t.orientable_iff h h']
  split_ifs with o
  · exact congrArg some (t.absoluteDegree_eq o.1 (hg.mp o.1) o.2 hk fun _ => .rfl)
  · rfl

theorem absDegree?_family {P : Type} [TopologicalSpace P] [PreconnectedSpace P]
    {f : P → X → Y} {K : P → Set X}
    (hg : ∀ p, ∃ i, FredholmEquation a b (f p) i) (hc : ∀ p x, SmoothFamilyAt f p x)
    (hk : ∀ p, IsolatedFamilyAt a f K p) (p q : P) :
    absDegree? a b (f p) (K p) = absDegree? a b (f q) (K q) := by
  obtain ⟨i, hi⟩ := hg p
  have hall : ∀ t, FredholmEquation a b (f t) i := fun t => (family_global hg hc p t).mp hi
  unfold absDegree?
  rw [← family_global hg hc p q, ← family_orientable hall hc p q]
  split_ifs with h
  · have h0 : ∀ t, FredholmEquation a b (f t) 0 := fun t => (family_global hg hc p t).mp h.1
    rw [family_absoluteDegree h0 hc hk p q h.2]
  · rfl

theorem absDegree?_zeros_post {A : Set X}
    (h : FredholmEquation a b f i) (hk : IsolatedLocus a f (zeros f A))
    (e : Y ≃L[ℝ] Y') (he : ∀ g y, e (b.lin g y) = b'.lin g (e y))
    (hf : ∀ x, e (f x) = f' x) :
    absDegree? a b f (zeros f A) = absDegree? a b' f' (zeros f' A) := by
  rw [absDegree?_post h hk e he hf]
  congr 1
  ext x
  change x ∈ A ∧ f x = 0 ↔ x ∈ A ∧ f' x = 0
  rw [← hf, map_eq_zero_iff _ e.injective]

end
end Yamabe.Degree

end
end
end OAI
