module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Abelian varieties and 1-motives

Shared definitions for the 1-motive periods and CM periods. See in
particular Paper 2 (02-systems).

* We take "abelian variety" over a field in the standard form of a
  smooth geometrically connected **projective** commutative group variety.
* We use split 1-motives (the papers need the case of an algebraically
  closed base field). The weight filtration is part of the data, via
  a presentation as an extension of an abelian variety by a split
  torus; the lattice has an ordered basis.
* We take extensions (by a split torus or vector group) in terms of
  torsors locally split in the Zariski topology, expressed using
  surjectivity on points with values in local rings.
* Universal means initial among vector extensions, in the two versions
  for a group and for a 1-motive.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G H K : AGp S} {R : Type} [CommRing R]

/-- Smooth and geometrically connected. -/
structure Good (G : AGp S) : Prop where
  smooth : Smooth G.alg.π
  geo : GeometricallyConnected G.alg.π

/-- Abelian variety (strongly projective abelian scheme if the
base is more general than Spec of a field). -/
structure AbVar (G : AGp S) : Prop extends Good G where
  projective : IsProjective G.alg.π

lemma AbVar.proper (h : G.AbVar) : IsProper G.alg.π :=
  have := h.projective
  IsProjective.isProper _

/-- Coordinates as a product of additive groups. -/
structure VectorCoords (G : AGp S) (ι : Type) where
  pt {R : Type} [CommRing R] (s : S.pt R) : G.pt s ≃+ (ι → R)
  naturality {R R' : Type} [CommRing R] [CommRing R']
      {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s')
      (x : G.pt s) (i : ι) :
    pt s' (G.map φ h x) i = φ (pt s x i)

/-- Coordinates as a product of multiplicative groups. -/
structure TorusCoords (G : AGp S) (ι : Type) where
  pt {R : Type} [CommRing R] (s : S.pt R) : G.pt s ≃+ (ι → Additive Rˣ)
  naturality {R R' : Type} [CommRing R] [CommRing R']
      {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s')
      (x : G.pt s) (i : ι) :
    (pt s' (G.map φ h x) i).toMul =
      Units.map φ.toMonoidHom (pt s x i).toMul

def IsVector (G : AGp S) : Prop :=
  ∃ (ι : Type) (_ : Finite ι), Nonempty (G.VectorCoords ι)

def IsTorus (G : AGp S) : Prop :=
  ∃ (ι : Type) (_ : Finite ι), Nonempty (G.TorusCoords ι)

/-- Short exact sequence (with the projection Zariski locally split,
in the finite-type over a field setting). -/
structure Extension (i : G ⟶ H) (p : H ⟶ K) : Prop where
  inj {R : Type} [CommRing R] (s : S.pt R) : Function.Injective (i.pt s)
  exact {R : Type} [CommRing R] (s : S.pt R) : Function.Exact (i.pt s) (p.pt s)
  surj {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) : Function.Surjective (p.pt s)

lemma Extension.zero_pt {i : G ⟶ H} {p : H ⟶ K} (h : Extension i p)
    {s : S.pt R} (x : G.pt s) : p.pt s (i.pt s x) = 0 :=
  (h.exact s _).mpr ⟨_, rfl⟩

@[reassoc] lemma Extension.zero {i : G ⟶ H} {p : H ⟶ K} (h : Extension i p) :
    i ≫ p = 0 := Hom.ext fun _ x => h.zero_pt x

/-- `G` presented as a split-torus extension of an abelian variety. -/
structure SemiData (G : AGp S) where
  A : AGp S
  T : AGp S
  i : T ⟶ G
  p : G ⟶ A
  av : A.AbVar
  torus : T.IsTorus
  seq : Extension i p

def Semi (G : AGp S) : Prop := Nonempty G.SemiData

/-- Extension by a vector group. -/
structure VecExt (G : AGp S) where
  total : AGp S
  ker : AGp S
  i : ker ⟶ total
  p : total ⟶ G
  vector : ker.IsVector
  seq : Extension i p

/-- Universal vector extension of a group. -/
def VecExt.Universal (E : G.VecExt) : Prop :=
  ∀ E' : G.VecExt, ∃! f : E.total ⟶ E'.total, f ≫ E'.p = E.p

end OAI.NumberTheory.Transcendence.AGp

namespace OAI.NumberTheory.Transcendence

/-- Split 1-motive with presentation of weight filtration and
ordered basis of the lattice. -/
structure OneMotive (k : Type) [Field k] where
  G : AGp (Sp k)
  semi : G.SemiData
  r : ℕ
  u : (Fin r → ℤ) →+ G.ratPt

namespace OneMotive

variable {k : Type} [Field k] {M : OneMotive k}

/-- Lattice (graded piece of weight zero). -/
abbrev Y (M : OneMotive k) := Fin M.r → ℤ

/-- A vector extension, with a lift of `u`. -/
structure VecExt (M : OneMotive k) extends M.G.VecExt where
  u : M.Y →+ total.ratPt
  projects (y : M.Y) : p.pt _ (u y) = M.u y

/-- Universal vector extension of a 1-motive. -/
def VecExt.Universal (E : M.VecExt) : Prop :=
  ∀ E' : M.VecExt, ∃! f : E.total ⟶ E'.total, f ≫ E'.p = E.p ∧ ∀ y, f.pt _ (E.u y) = E'.u y

end OneMotive
end OAI.NumberTheory.Transcendence
