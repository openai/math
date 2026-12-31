module

public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Marker
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.AG.Orientation
public import OAI.NumberTheory.Langlands.AG.Integrate
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG _root_.CategoryTheory

variable {n : ℕ} {E : Type} {w : List (Step n E)} {k : Type} [CommRing k]

open Space MvPolynomial
namespace Rialto

/-- Smooth and projective of relative dimension d. -/
structure Court (X : Space k) (d : ℕ) : Prop where
  smooth : Smooth (toPt X)
  fibers : FibersPureDim (toPt X) d
  projective : ProjMap (toPt X)
  qp : QP X

class CourtAPI : Prop where
  court {k : Type} [CommRing k] {X : Space k} {d : ℕ} {S} :
    Palace X d S → Court X d
  velvet {n : ℕ} {E : Type} {w : List (Step n E)}
      (a : Mosaic w) (k : Type) [CommRing k] :
    Palace (a.velvet k) a.dim (picSpan (a.ruff k))
  cast {n : ℕ} {E : Type} (P : Profile n E)
      (a : Mosaic P.word) (k : Type) [CommRing k] :
    Palace (P.castSpace a k) (P.castDim a) (picSpan (P.castLine a k))

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

/-- Chow properties (abstract BM data and laws). -/
structure Panorama (X : Space k) (d : ℕ) {ι : Type} (L : ι → QC.Line X) : Prop where
  bsmooth : BSmooth (toPt X) d
  bproper : BProper (toPt X)
  generate {x : A X} {i : ℕ} (h : x.HasDegree (i : ℤ)) :
    ∃ p : MvPolynomial ι ℚ, p.IsHomogeneous i ∧ aeval (fun j => c1 (L j)) p = x
  outside {x : A X} {i : ℤ} (h : x.HasDegree i) (hi : i ∉ Set.Icc 0 (d : ℤ)) : x = 0
  top_test {x : A X} (h : x.HasDegree (d : ℤ))
      (hx : (flatOp (toPt X)).integral x = 0) : x = 0
  top_one : ∃ x : A X, x.HasDegree (d : ℤ) ∧ (flatOp (toPt X)).integral x = 1

variable (k) in
class MassAPI : Prop where
  panorama {X : Space k} {d : ℕ} {ι : Type} {L : ι → QC.Line X} :
    Palace X d (picSpan L) → Panorama X d L
  /-- Product of powers on auxiliary factors. -/
  cast_integral {n : ℕ} {E : Type} (P : Profile n E)
      (a : Mosaic P.word) (x : A (a.velvet k)) (e : P.Aux → ℕ) :
    (flatOp (toPt (P.castSpace a k))).integral
      (A.pull (P.castVelvet a k) x * ∏ i, c1 (P.castLine a k (.inr i)) ^ e i) =
    if e = P.dim then (flatOp (toPt (a.velvet k))).integral x else 0

end Rialto
open Rialto

section
variable [CourtAPI] (a : Mosaic w) (P : Profile n E) (b : Mosaic P.word)
  (k : Type) [CommRing k]

lemma Mosaic.velvet_court : Court (a.velvet k) a.dim :=
  CourtAPI.court (CourtAPI.velvet a k)

lemma Profile.cast_court : Court (P.castSpace b k) (P.castDim b) :=
  CourtAPI.court (CourtAPI.cast P b k)

lemma Profile.Marker.court {P : Profile n E} {b : Mosaic P.word}
    {k : Type} [CommRing k] (z : P.Marker b k) : Court z.C z.m :=
  CourtAPI.court z.palace

end

variable [CourtAPI] (a : Mosaic w) (P : Profile n E) (b : Mosaic P.word)
  (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [MassAPI k]

lemma Mosaic.velvet_panorama : Panorama (a.velvet k) a.dim (a.ruff k) :=
  MassAPI.panorama (CourtAPI.velvet a k)

lemma Profile.cast_panorama : Panorama (P.castSpace b k) (P.castDim b) (P.castLine b k) :=
  MassAPI.panorama (CourtAPI.cast P b k)

omit [CourtAPI] in
lemma Profile.Marker.panorama {P : Profile n E} {b : Mosaic P.word}
    {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [MassAPI k] (z : P.Marker b k) :
    Panorama z.C z.m (fun i => (P.castLine b k i).pull z.ι) :=
  MassAPI.panorama z.palace

end OAI.NumberTheory.Langlands.LatticeModifications
