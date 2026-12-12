module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Induction
public import Mathlib.RingTheory.AdicCompletion.Basic

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.SFT

/-- Closed immersion with affine complement. -/
structure AffineCut {S : Scheme.{0}} {X Y : SFT S} (i : X ⟶ Y) : Prop where
  closed : IsClosedImmersion i.hom
  affine : IsAffineOpen (i.hom.ker.support.compl)

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Deep.Weil.Pencil

variable {R : Type} [CommRing R]

abbrev Line (R : Type) [CommRing R] : SchFT R :=
  PSpace.rel (Fin 2) (Sp R)

/-- On field-valued points, looks like a finite set of sections. -/
def SplitPoints (N : SchFT R) : Prop :=
  ∃ (J : Type) (_ : Finite J) (s : J → (SFT.base (Sp R) ⟶ N)),
    ∀ (k : Type) [Field k] (x : (Sp R).pt k),
      Function.Bijective (fun j => (s j).pt (SFT.basePt x))

abbrev Coord (d : ℕ) := Bool × Fin d

abbrev Space (R : Type) [CommRing R] (d : ℕ) :=
  PSpace.rel (Coord d) (Sp R)

/-- Set-theoretic split quadric condition. -/
def QuadEquation {d : ℕ} {Q : SchFT R} (i : Q ⟶ Space R d) : Prop :=
  ∀ (k : Type) [Field k] (x : (Sp R).pt k) (y : (Space R d).pt x)
      (v : Coord d → k), PSpace.Rep (PSpace.relPt y) v →
    (y ∈ Set.range i.pt ↔ ∑ j, v (false, j) * v (true, j) = 0)

abbrev z (d : ℕ) := 2*d - 1

/-- Data for counting via second moments, with excision squares.

We impose only some properties. In the intended construction,
`Y` is a pencil of hypersurfaces in `X`;
`Z` is its self-product over the projective line; `U` is the
union of two copies of `Y × X` inside `X × P¹ × X`; `W` a
desingularization of `Z`. The other letters are `N` (centers)
and `Q` (the exceptional quadric over each center). -/
structure Setup (X : SchFT R) (d : ℕ) where
  Y : SchFT R
  Z : SchFT R
  U : SchFT R
  W : SchFT R
  N : SchFT R
  Q : SchFT R
  projY : IsProjective Y.π
  projZ : IsProjective Z.π
  projU : IsProjective U.π
  projW : IsProjective W.π
  projN : IsProjective N.π
  projQ : IsProjective Q.π
  smoothY : Smooth Y.π
  smoothW : Smooth W.π
  smoothN : Smooth N.π
  smoothQ : Smooth Q.π
  dimY (y : Y.X) : Y.π.rdim y = d
  dimW (w : W.X) : W.π.rdim w = z d
  dimN (n : N.X) : N.π.rdim n = 0
  dimQ (q : Q.X) : Q.π.rdim q = z d - 1
  iY : Y ⟶ X.prod (Line R)
  cutY : SFT.AffineCut iY
  iU : U ⟶ (X.prod (Line R)).prod X
  cutU : SFT.AffineCut iU
  iQ : Q ⟶ Space R d
  cutQ : SFT.AffineCut iQ
  equation : QuadEquation iQ
  split : SplitPoints N
  -- Self-product
  f : Y ⟶ Line R
  p₁ : Z ⟶ Y
  p₂ : Z ⟶ Y
  product : IsPullback p₁.hom p₂.hom f.hom f.hom
  -- Union square
  l₁ : Z ⟶ Y.prod X
  l₂ : Z ⟶ Y.prod X
  u₁ : Y.prod X ⟶ U
  u₂ : Y.prod X ⟶ U
  union_pb : IsPullback l₁.hom l₂.hom u₁.hom u₂.hom
  union_exc : IsProperExcision u₁.hom u₂.hom
  -- Exceptional square
  e : N.prod Q ⟶ W
  n : N ⟶ Z
  r : W ⟶ Z
  res_pb : IsPullback (N.fst Q).hom e.hom n.hom r.hom
  res_exc : IsProperExcision n.hom r.hom

attribute [instance] Setup.projY Setup.projZ Setup.projU Setup.projW Setup.projN Setup.projQ
attribute [instance] Setup.smoothY Setup.smoothW Setup.smoothN Setup.smoothQ

/-- Assembly interface for existence of pencil geometry. -/
class Geometry : Prop where
  exists_setup
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    {k : Type} [Field k] [IsAlgClosed k]
    (σ : R →+* k) (hs : Function.Surjective σ) (h2 : (2 : k) ≠ 0)
    (X : SchFT R) [IsProjective X.π] [Smooth X.π]
    (d : ℕ) (hd : 3 ≤ d) (hdim : ∀ x : X.X, X.π.rdim x = d) :
    Nonempty (Setup X d)

end OAI.NumberTheory.Transcendence.Deep.Weil.Pencil

namespace AlgebraicGeometry.SFT

variable {S S' : Scheme.{0}} {X Y : SFT S} {X' Y' : SFT S'}

private lemma support_eq (i : X ⟶ Y) [IsClosedImmersion i.hom] :
    (i.hom.ker.support : Set Y.X) = Set.range i.hom :=
  i.hom.support_ker.trans i.hom.isClosedEmbedding.isClosed_range.closure_eq

lemma AffineCut.of_isPullback {i : X ⟶ Y} {i' : X' ⟶ Y'} (hi : AffineCut i)
    {a : X'.X ⟶ X.X} {b : Y'.X ⟶ Y.X}
    (sq : IsPullback a i'.hom i.hom b) [IsAffineHom b] :
    AffineCut i' := by
  have := hi.closed
  have : IsClosedImmersion i'.hom := MorphismProperty.of_isPullback sq hi.closed
  refine ⟨this, ?_⟩
  have e : i'.hom.ker.support.compl = b ⁻¹ᵁ i.hom.ker.support.compl := by
    apply SetLike.coe_injective
    change (i'.hom.ker.support : Set Y'.X)ᶜ = (b ⁻¹' (i.hom.ker.support : Set Y.X))ᶜ
    rw [support_eq, support_eq]
    congr 1
    simpa using Scheme.image_preimage_eq_of_isPullback sq Set.univ
  rw [e]
  exact hi.affine.preimage b

lemma AffineCut.of_cart {i : X ⟶ Y} {i' : X' ⟶ Y'} (hi : AffineCut i)
    {g : S' ⟶ S} [IsAffineHom g] {a : Cart g X' X} {b : Cart g Y' Y}
    (sq : a.Comm b i' i) : AffineCut i' :=
  have : IsAffineHom b.hom := MorphismProperty.of_isPullback b.pb.flip inferInstance
  hi.of_isPullback sq.pb

lemma AffineCut.baseChange {i : X ⟶ Y} (hi : AffineCut i)
    (g : S' ⟶ S) [IsAffineHom g] :
    AffineCut (i.baseChange g) :=
  hi.of_cart (comm_baseChange i g)

end AlgebraicGeometry.SFT
