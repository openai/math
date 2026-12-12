module

public import OAI.NumberTheory.Transcendence.Geo.Katz.HConn
public import OAI.NumberTheory.Transcendence.Geo.QC.Disk
public import OAI.NumberTheory.Transcendence.Geo.Log.CohSpec
public import OAI.NumberTheory.Transcendence.Geo.Along.Naive
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Period
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB
public import OAI.NumberTheory.Transcendence.Geo.Betti.CellZig

/-!
# Horizontal comparison on a disk: interface

The relative logarithmic de Rham cohomology of a diagram of projective
families over (an open in) the affine line carries the Katz connection.
On a disk, a singular cohomology class gives rise to a solution of the
corresponding differential equation matching comparison at ordinary points.
This includes disks through a singular fiber; the expansion there is
characterized by a class supported at the singular fiber (when available).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Transcendence

/-! ## Specialization formulas -/

namespace Cell

open Geo

def PeriodNRel {K : Type} [CommRing K] (X : Cell (SchFT K))
    (s : K →+* ℂ) (i : ℤ) (x : X.HN i) (y : X.HB (Sp.pt s) ℂ i) : Prop :=
  ∃ z : X.HSh (SFT.anFunctor (Sp.pt s)) ℂ i,
    Zig y z ∧
    (X.cohNat (NtoHol s)).H i x = (X.cohNat (toHol s)).H i z

lemma PeriodNRel.periodRel {K : Type} [Field K] {X : Cell (SchFT K)}
    {s : K →+* ℂ} {i : ℤ} {x : X.HN i} {y : X.HB (Sp.pt s) ℂ i}
    (h : X.PeriodNRel s i x y) :
    X.PeriodRel s i (X.fromN i x) y := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨z, ?_, hz⟩
  rw [fromN_apply, holVia]
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← cohNat_comp, holRealize_unit,
    cohNat_comp, cohNat_comp, Cx.Hom.comp_H, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, he]

end Cell

namespace LogFam

variable {S T : LogSch} {J : Type*} [Category* J]

def toSFT (F : J ⥤ LogFam S) (h : ∀ j, IsSFT (F.obj j).π.hom) :
    J ⥤ SFT S.X where
  obj j := @SFT.mk _ _ (F.obj j).π.hom (h j)
  map a := ⟨(F.map a).hom.hom, congrArg LogSch.Hom.hom (F.map a).over⟩
  map_id j := SFT.Hom.ext <| congrArg (fun f => f.hom.hom) (F.map_id j)
  map_comp a b := SFT.Hom.ext <| congrArg (fun f => f.hom.hom) (F.map_comp a b)

attribute [local irreducible] DR hcoeff katz Tied DMap.hcell

variable {R : Type} [CommRing R] {U : Opens ℂ} {ι : Type} [Fintype ι]

/-- Comparison over a disk `e`. In a frame `b`, coordinates `f` are
horizontal and specialize to the given class `x`. -/
structure Solution (F : J ⥤ LogFam S) (h : ∀ j, IsSFT (F.obj j).π.hom)
    (p : S ⟶ T) (w : p.OneForm)
    {α : R →+* S.X.𝒪.Sections} (t d : R) (σ : R →+* HolFunc U)
    (e : C(U, S.X.pt ℂ))
    {W : Cell J} {i : ℤ} (b : HBasis F α W i ι)
    (x : (W.map (toSFT F h)).probeB e ℂ i) (f : ι → HolFunc U) : Prop where
  /-- Connection equation. -/
  horizontal (l : ι) :
    letI := drScalar F α
    σ d * HolFunc.derivative (f l) +
      ∑ m, σ (b.repr (katz F p w W i (b m)) l) * f m = 0
  /-- Specializations match the zigzag from relative
  algebraic dR through holomorphic dR to Betti cohomology on a fiber. -/
  specialize (z : U) {u : LogSch.units (Sp ℂ) ⟶ S}
    {Y : J ⥤ SchFT ℂ} (a : DMap (Y ⋙ ofSFT (Sp ℂ)) F u)
    (c : SFT.CartNat u.hom Y (toSFT F h))
    (hc : ∀ j, (c.app j).hom = (a.app j).hom.hom)
    (hz : u.hom.pt (Sp.pt (.id _)) = e z) :
    letI := drScalar F α
    (W.map Y).PeriodNRel (.id _) i
      (∑ m, f m z • (W.mapN Y i).symm (a.hcell W i (b m)))
      ((W.cartAlong c).pullB ℂ i hz ((W.map (toSFT F h)).evB ℂ i e z rfl x))
  /-- Compatibility with tying at a singular point. -/
  tied {z : U} (hz : (z : ℂ) = 0) {v : S.X.pt ℂ} (hv : e z = v)
    {Z : Sites.{0} J} {g : Z.Map (sites F)}
    (a : (topSites.pre (toSFT F h ⋙ SFT.anFunctor v)).Map Z)
    (sq : ∀ j, (g.comp a).app j = TopSite.map ((F.obj j).π.hom.anSupport v))
    {ζ : Z.hcellZ W i}
    (hzeta : Cell.Zig (W.mapS _ _ ℂ i ((W.map (toSFT F h)).evB ℂ i e z hv x))
      (a.contra W i (Int.castAddHom ℂ) ζ))
    {n : ℕ} {y} (hy : Tied F α g (t^n) ζ y) (l : ι) :
    letI := drScalar F α
    HolFunc.X U ^ n ∣ f l - σ (b.repr y l)

end LogFam

namespace LogFam

/-- Horizontal comparison theorem. The ground field comes with an
embedding in ℂ. Base is an open in the line with a log structure; a
single log differential; relative differentials good. Over a disk,
any Betti class gives a Solution.

Expected proof:

* On the probe write down analytic absolute log forms (analytic chain
  rule) and analytic relative log forms (plus algebraic base log
  constants). Relative forms compare by GAGA. This analytical version
  has the Katz connection, compatible with the algebraic one.
* Take the image of the given class in the analytical relative dR of
  the disk, expanded in the given frame by GAGA. This provides the
  desired functions. Indeed, the image is horizontal since it comes from
  the absolute complex. Moreover at fibers it gives comparison by
  naturality.
* At the center we have compatibility with tying. Indeed an analytical
  class vanishing after restriction mod powers to center vanishes mod
  powers globally, by the long exact sequence of the pair (on the
  complement the parameter is invertible).
-/
class DiskTheorem : Prop where
  solve {k R : Type} [Field k] [CommRing R]
    {S : LogSch} {p : S ⟶ LogSch.units (Sp k)} {w : p.OneForm}
    {J : Type} [SmallCategory J] {F : J ⥤ LogFam S}
    (tr : Transverse F p w) (proj : ∀ j, IsProjective (F.obj j).π.hom)
    (adm : ∀ j, (F.obj j).Admissible)
    (smooth : ∀ j, Smooth ((F.obj j).π.hom ≫ p.hom))
    {s : S.X ⟶ Sp R} [IsIso s] {g : k →+* R} {t d : R}
    (base : s ≫ Sp.map g = p.hom)
    (deriv : HasDeriv p w (s.spSections t) (s.spSections d))
    {κ : k →+* ℂ} {U : Opens ℂ} {σ : R →+* HolFunc U}
    (ball : ∃ z r, 0 < r ∧ (U : Set ℂ) = Metric.ball z r)
    (disk : QC.IsDiskMap κ g t σ)
    {e : C(U, S.X.pt ℂ)} (he : ∀ z, s.pt (e z) = QC.diskPt σ z)
    {W : Cell J} {i : ℤ} {ι : Type} [Fintype ι]
    (b : HBasis F s.spSections W i ι)
    (h : ∀ j, IsSFT (F.obj j).π.hom)
    (x : (W.map (toSFT F h)).probeB e ℂ i) :
    ∃ f, Solution F h p w t d σ e b x f

end LogFam

end OAI.NumberTheory.Transcendence
