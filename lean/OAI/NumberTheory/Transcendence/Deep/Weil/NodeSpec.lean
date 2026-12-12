module

public import OAI.NumberTheory.Transcendence.Deep.Weil.PencilSpec
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Defs

/-!
# Weil pencil: resolving nodes

Geometry used in constructing `Pencil.Setup` (`PencilSpec.lean`):
`Resolution` carries the output portion. We resolve a scheme with local
models either smooth or a split quadric cone. In the latter case, we
conveniently allow the hypothesis in the form of a single quadratic
equation, at the stalk in a smooth ambient space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Weil.Pencil

/-- Split quadratic. -/
def quad {d : ℕ} {A : Type*} [CommRing A] (x : Coord d → A) : A :=
  ∑ j, x (false,j) * x (true,j)

/-- Open neighborhood presented as a quadric in local coordinates. -/
def IsNode {Z S : Scheme.{0}} (d : ℕ) (p : Z ⟶ S) (a : Z) : Prop :=
  ∃ (T X : Scheme.{0}) (j : T ⟶ Z) (i : T ⟶ X) (f : X ⟶ S)
      (t : T) (x : Coord d → X.Os (i t)),
    IsOpenImmersion j ∧ j t = a ∧ IsClosedImmersion i ∧ j ≫ p = i ≫ f ∧
    f.Chart (i t) x ∧ (∀ k, ¬ IsUnit (x k)) ∧
    i.ker.stalk (i t) = Ideal.span {quad x}

variable {R : Type} [CommRing R]

/-- The exceptional square part of `Setup`. -/
structure Resolution (Z : SchFT R) (d : ℕ) where
  W : SchFT R
  N : SchFT R
  Q : SchFT R
  projW : IsProjective W.π
  projN : IsProjective N.π
  projQ : IsProjective Q.π
  smoothW : Smooth W.π
  smoothN : Smooth N.π
  smoothQ : Smooth Q.π
  dimW (w : W.X) : W.π.rdim w = z d
  dimN (n : N.X) : N.π.rdim n = 0
  dimQ (q : Q.X) : Q.π.rdim q = z d - 1
  iQ : Q ⟶ Space R d
  cutQ : SFT.AffineCut iQ
  equation : QuadEquation iQ
  split : SplitPoints N
  e : N.prod Q ⟶ W
  n : N ⟶ Z
  r : W ⟶ Z
  res_pb : IsPullback (N.fst Q).hom e.hom n.hom r.hom
  res_exc : IsProperExcision n.hom r.hom

class NodeResolution : Prop where
  resolve
    {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    {k : Type} [Field k] [IsAlgClosed k]
    (σ : A →+* k) (hs : Function.Surjective σ)
    (Z : SchFT A) [IsProjective Z.π] (d : ℕ)
    (localModel : ∀ x : Z.pt (Sp.pt σ),
      (Z.π.SmoothAt x.val.support ∧ Z.π.rdim x.val.support = z d) ∨
      IsNode d Z.π x.val.support) :
    Nonempty (Resolution Z d)

end OAI.NumberTheory.Transcendence.Deep.Weil.Pencil
