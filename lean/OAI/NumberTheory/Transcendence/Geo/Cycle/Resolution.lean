module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Betti
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.Betti.Dual

/-!
# Resolving a cycle

For the Abel–Jacobi integration formula.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.SFT.Cycles

variable {k : Type} [Field k] {X : SchFT k} {a : ℕ}

/-- A resolution, i.e. smooth projective model mapping to the reduced support,
isomorphism over a dense open with dense preimage. Here `d` is the dimension
of the components of the cycle. -/
structure Resolution (c : X.Cycles a) (d : ℕ) where
  W : SchFT k
  map : W ⟶ X.redSub c.support
  [smooth : Smooth W.π]
  [projective : IsProjective W.π]
  rdim (w : W.X) : W.π.rdim w = d
  birational : ∃ (U : SchFT k) (i : U ⟶ W) (j : U ⟶ X.redSub c.support),
    IsPullback i (𝟙 U) map j ∧ IsOpenImmersion j.hom ∧ DenseRange i.hom ∧ DenseRange j.hom

attribute [instance] Resolution.smooth Resolution.projective

namespace Resolution

open OAI.NumberTheory.Transcendence.Betti

variable {c : X.Cycles a} {d : ℕ} (R : c.Resolution d)

abbrev mor : R.W ⟶ X := R.map ≫ X.redImm c.support

/-- Normalization of a functional on top cohomology: evaluates on any point
orientation class to the multiplicity of the component. -/
def IsFundamental (τ : k →+* ℂ) (L : cohom ℤ (R.W.pt (Sp.pt τ)) (2*d) → ℤ) : Prop :=
  ∀ (w : R.W.pt (Sp.pt τ)) (η : R.W.X), IsMax η → w.1.support ≤ η →
    L (πH ℤ _ _ (theta ℤ d {w})) = c.coeff (R.mor.hom η)

/-- Top degree computations for the resolution.
In particular, the duality functional induced by a lift of the cycle
class has boundary the weighted fundamental class. -/
structure Facts (R : c.Resolution d) (τ : k →+* ℂ) : Prop where
  component (w : R.W.X) : ∃! η : R.W.X, IsMax η ∧ w ≤ η
  generic {η : R.W.X} (hη : IsMax η) : IsMax (R.map.hom η)
  pull (A : Type) [CommRing A] :
    Function.Bijective (pullH A (R.map.an (Sp.pt τ)) (2*d))
  vanish (A : Type) [CommRing A] :
    Subsingleton (cohom A ((X.redSub c.support).pt (Sp.pt τ)) (2*d+1))
  vanishW (A : Type) [CommRing A] :
    Subsingleton (cohom A (R.W.pt (Sp.pt τ)) (2*d+1))
  unique {L L' : cohom ℤ (R.W.pt (Sp.pt τ)) (2*d) →ₗ[ℤ] ℤ} :
    R.IsFundamental τ L → R.IsFundamental τ L' → L = L'
  fundamental (ha : 0 < a) (u : cohom ℤ ((X.complSub c.support).pt (Sp.pt τ)) (2*a-1))
      (hu : δH ℤ _ (sub_add_cancel ..) u = c.bettiClass τ c.support)
      (L : cohom ℤ (R.W.pt (Sp.pt τ)) (2*d) → ℤ)
      (hL : ∀ v, L (pullH ℤ (R.map.an (Sp.pt τ)) _ v) =
        dualPair ((X.redImm c.support).an (Sp.pt τ)) ((X.complImm c.support).an (Sp.pt τ))
          (a+d) (by omega) u (δH ℤ _ rfl v)) :
      R.IsFundamental τ L

end Resolution
end AlgebraicGeometry.SFT.Cycles

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry

class CycleResolutionKit : Prop where
  exists_resolution {k : Type} [Field k] [CharZero k] {X : SchFT k}
      [Smooth X.π] [IsProjective X.π] {a d : ℕ}
      (dim : ∀ x, X.π.rdim x = a+d) (c : X.Cycles a) :
      Nonempty (c.Resolution d)
  facts {k : Type} [Field k] {X : SchFT k}
      [Smooth X.π] [IsProjective X.π] {a d : ℕ}
      (dim : ∀ x, X.π.rdim x = a+d) {c : X.Cycles a}
      (R : c.Resolution d) (τ : k →+* ℂ) :
      R.Facts τ

end OAI.NumberTheory.Transcendence
