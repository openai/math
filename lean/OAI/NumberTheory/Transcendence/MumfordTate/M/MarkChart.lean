module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkClosedCenter
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamStrict
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCart
public import OAI.NumberTheory.Transcendence.Geo.Log.Uniform

/-!
# Relative cohomology on charts

Notation and functoriality wrt base change for measuring lines.

The groups `chartH` are just abbreviations. For convenience we
provide a global instance for the scalar action (when the base
is over a polynomial ring with one divisor), on the `DR` level.
This is the standard `drScalar` instance from the identity
affine space coordinates.

Typical performance advice:

    open OAI.NumberTheory.Transcendence.LogFam
    attribute [local irreducible] DR DMap.hcell

* `C.chartH c W i` relative log de Rham cohomology
* `C.UniformChart c W` good freeness/BC condition
* `NcfLine.Cart.chartPull` for compatible charts; provides base
  change isomorphisms when uniform
* `series` of a beacon in an affine frame
* `MarkerSpread` interface for Frobenius
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M
open LogFam LogSch

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
variable {f : R →+* R'} {g : R' →+* R''}
variable {J : Type} [SmallCategory J]

instance instChartScalar {D : (Sp R[X]).IdealSheafData} (F : J ⥤ LogFam (ofOne D)) :
    Cx.ScalarF R[X] (DR F) :=
  drScalar F (spScalars _)

attribute [local irreducible] DR DMap.hcell

namespace MeasuringChart.Cast

variable {S S' : Scheme.{0}} {s : S ⟶ Sp R} {s' : S' ⟶ Sp R'}
  {D : S.IdealSheafData} {D' : S'.IdealSheafData} {u : S' ⟶ S}
  {c : MeasuringChart s D} {c' : MeasuringChart s' D'}

lemma mapLog_square (h : c'.Cast f u c) :
    h.mapLog.hom ≫ 𝟙 (Sp R[X]) = 𝟙 (Sp R'[X]) ≫ Sp.map (mapRingHom f) :=
  (Category.comp_id _).trans (Category.id_comp _).symm

lemma mapLog_mapSec (h : c'.Cast f u c) (p : R[X]) :
    h.mapLog.mapSec (spScalars _ p) = spScalars _ (mapRingHom f p) :=
  h.mapLog.mapSec_spScalars _ h.mapLog_square _

end MeasuringChart.Cast

namespace NcfLine

variable {ι : Type} [Fintype ι]
variable {C : NcfLine J ι R} {C' : NcfLine J ι R'} {C'' : NcfLine J ι R''}
variable {c : MeasuringChart C.s C.D} {c' : MeasuringChart C'.s C'.D}
variable {c'' : MeasuringChart C''.s C''.D}

abbrev chartH (C : NcfLine J ι R) (c : MeasuringChart C.s C.D)
    (W : Cell J) (i : ℤ) :=
  hcell (C.chartLog c) W i

abbrev UniformChart (C : NcfLine J ι R) (c : MeasuringChart C.s C.D)
    (W : Cell J) :=
  Uniform (C.chartLog c) (𝟙 (Sp R[X])) W

namespace Cart

abbrev chartPull (a : C'.Cart f C) (h : c'.Cast f a.hom c)
    (W : Cell J) (i : ℤ) : C.chartH c W i →+ C'.chartH c' W i :=
  (a.chartLog h).hcell W i

lemma chartPull_smul (a : C'.Cart f C) (h : c'.Cast f a.hom c)
    (W : Cell J) (i : ℤ) (p : R[X]) (x : C.chartH c W i) :
    a.chartPull h W i (p • x) = mapRingHom f p • a.chartPull h W i x :=
  (a.chartLog h).hcell_smul _ h.mapLog_mapSec W i p x

lemma chartPull_id (C : NcfLine J ι R) (c : MeasuringChart C.s C.D)
    (W : Cell J) (i : ℤ) :
    (id C).chartPull (.refl c) W i = AddMonoidHom.id _ := by
  rw [← DMap.hcell_id]
  apply DMap.hcell_congr
  intro j
  apply ofDivisors_ext
  exact congrArg (fun d => ((d.app j).hom)) (id_chart C c)

lemma chartPull_comp (b : C''.Cart g C') (a : C'.Cart f C)
    (k : c''.Cast g b.hom c') (h : c'.Cast f a.hom c)
    (W : Cell J) (i : ℤ) :
    (b.comp a).chartPull (k.comp h) W i =
      (b.chartPull k W i).comp (a.chartPull h W i) := by
  calc
    _ = ((a.chartLog h).comp (b.chartLog k)).hcell W i :=
      DMap.hcell_congr ((b.comp a).chartLog (k.comp h))
        ((a.chartLog h).comp (b.chartLog k))
        (fun j => ofDivisors_ext (congrArg (fun d => (d.app j).hom) (comp_chart b a k h))) W i
    _ = _ := DMap.hcell_comp (b.chartLog k) (a.chartLog h) W i

lemma chartPull_comp_apply (b : C''.Cart g C') (a : C'.Cart f C)
    (k : c''.Cast g b.hom c') (h : c'.Cast f a.hom c)
    (W : Cell J) (i : ℤ) (x : C.chartH c W i) :
    (b.comp a).chartPull (k.comp h) W i x =
      b.chartPull k W i (a.chartPull h W i x) := by
  rw [chartPull_comp]
  rfl

lemma chartPull_congr {f' : R →+* R'} {a : C'.Cart f C} {a' : C'.Cart f' C}
    (e : f = f') (ea : a.cast e = a')
    (h : c'.Cast f a.hom c) (h' : c'.Cast f' a'.hom c)
    (W : Cell J) (i : ℤ) :
    a.chartPull h W i = a'.chartPull h' W i := by
  subst e a'; rfl

lemma chartPull_factor {u : R →+* R''} (a : C'.Cart f C) (b : C''.Cart u C)
    (g : R' →+* R'') (e : g.comp f = u)
    (h : c'.Cast f a.hom c)
    (k : c''.Cast g (b.factor a g e).hom c')
    (l : c''.Cast u b.hom c)
    (W : Cell J) (i : ℤ) (x : C.chartH c W i) :
    (b.factor a g e).chartPull k W i (a.chartPull h W i x) =
      b.chartPull l W i x := by
  exact (chartPull_comp_apply (b.factor a g e) a k h W i x).symm.trans
    (DFunLike.congr_fun (chartPull_congr e.symm (factor_comp ..).symm l (k.comp h) W i).symm x)

end Cart

open Module (Basis)
variable {W : Cell J} {i : ℤ} {I : Type}

namespace UniformChart

variable (u : C.UniformChart c W)
include u

lemma moduleFinite (i : ℤ) : Module.Finite R[X] (C.chartH c W i) :=
  u.finite i

lemma moduleFree (i : ℤ) : Module.Free R[X] (C.chartH c W i) :=
  u.free i

lemma noeth [IsNoetherianRing R] (i : ℤ) :
    HNoeth (C.chartLog c) (spScalars _) W i := by
  change IsNoetherian R[X] (C.chartH c W i)
  let := u.moduleFinite i
  infer_instance

lemma isFrame (b : Basis I R[X] (C.chartH c W i)) :
    IsFrame b :=
  u.frame b

lemma cart (a : C'.Cart f C) (h : c'.Cast f a.hom c) :
    C'.UniformChart c' W := by
  let : IsIso (𝟙 (Sp R[X])) := IsIso.id _
  let : IsIso (𝟙 (Sp R'[X])) := IsIso.id _
  exact u.baseChange _ (a.chartLog_isBC h)

lemma chartPull (a : C'.Cart f C) (h : c'.Cast f a.hom c) (i : ℤ) :
    IsBC (mapRingHom f) (a.chartPull h W i) := by
  let : IsIso (𝟙 (Sp R[X])) := IsIso.id _
  let : IsIso (𝟙 (Sp R'[X])) := IsIso.id _
  exact u.isBC _ _ (a.chartLog_isBC h) h.mapLog_square i

lemma exists_cart_basis (a : C'.Cart f C) (h : c'.Cast f a.hom c)
    (b : Basis I R[X] (C.chartH c W i)) :
    ∃ b' : Basis I R'[X] (C'.chartH c' W i),
      ∀ s, a.chartPull h W i (b s) = b' s :=
  let e := u.chartPull a h i
  ⟨e.basis b, fun s => (e.basis_apply b s).symm⟩

lemma exists_fin_basis [Nontrivial R] (i : ℤ) :
    ∃ n : ℕ, Nonempty (Basis (Fin n) R[X] (C.chartH c W i)) := by
  have := u.moduleFinite i
  have := u.moduleFree i
  exact ⟨_, ⟨Module.finBasis ..⟩⟩

end UniformChart

end NcfLine
end OAI.NumberTheory.Transcendence.MumfordTate.M

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.NcfLine

open LogFam LogSch
open Module (Basis)
attribute [local irreducible] DR DMap.hcell

variable {R R' : Type} [CommRing R] [CommRing R'] {f : R →+* R'}
variable {ι α : Type} [Fintype ι] [LinearOrder α] [Fintype α]
variable {C : NcfLine (Cube α) ι R} {C' : NcfLine (Cube α) ι R'}
variable {r : ℕ} {I : Type}

abbrev AffBasis (C : NcfLine (Cube α) ι R) (r : ℕ) (I : Type) :=
  Basis I R[X] (C.chartH C.aff (Cube.baseCell α) r)

abbrev centerMap (C : NcfLine (Cube α) ι R) :
    (centerSites C.affine).Map (sites (C.chartLog C.aff)) :=
  centerIn C.affine

omit [LinearOrder α] [Fintype α] in
lemma center_covers (C : NcfLine (Cube α) ι R) :
    CoversZero (C.chartLog C.aff) (𝟙 (Sp R[X])) C.centerMap where
  closed := closed_centerIn _
  unit j p hp := centerIn_covers C.affine j p hp

def series (C : NcfLine (Cube α) ι R) (b : C.Beacon r) (e : C.AffBasis r I) :
    I → PowerSeries R :=
  LogFam.series (C.chartLog C.aff) (spScalars _) C.centerMap b.zeta e

abbrev AffTied (C : NcfLine (Cube α) ι R) (b : C.Beacon r) (n : ℕ)
    (x : C.chartH C.aff (Cube.baseCell α) r) :=
  LogFam.Tied (C.chartLog C.aff) (spScalars R[X]) C.centerMap (Polynomial.X ^ n) b.zeta x

lemma aff_centered (C : NcfLine (Cube α) ι R) :
    LogFam.Centered (C.chartLog C.aff) (spScalars R[X]) C.centerMap
      Polynomial.X (Cube.baseCell α) :=
  C.center_covers.centered _

namespace Cart
variable (a : C'.Cart f C)

abbrev affCenter : (centerSites C'.affine).Map (centerSites C.affine) :=
  M.Beacon.centerSitesMap a.affine (by simp)

omit [LinearOrder α] [Fintype α] in
lemma affCenter_square :
    (a.chartLog a.aff).sitesMap.comp C'.centerMap =
      C.centerMap.comp a.affCenter :=
  Sites.Map.ext (funext fun _ => TopSite.geom_ext (fun _ => rfl))

variable [CenterExcision]

lemma affCenter_zeta (b : C.Beacon r) :
    a.affCenter.hcellZ (Cube.baseCell α) r b.zeta = (a.beacon b).zeta :=
  hcellZ_zeta a.affine _ b

lemma affTied {b : C.Beacon r} {n : ℕ} {x} (h : C.AffTied b n x) :
    C'.AffTied (a.beacon b) n (a.chartPull a.aff _ _ x) := by
  have k := h.map (a.chartLog a.aff) _ a.aff.mapLog_mapSec _ a.affCenter_square
  rw [a.affCenter_zeta, _root_.map_pow,
      show mapRingHom f Polynomial.X = Polynomial.X by simp] at k
  exact k

end Cart

open PolynomialFrame

namespace UniformChart

variable [IsNoetherianRing R]
variable (u : C.UniformChart C.aff (Cube.baseCell α))
include u

lemma coeff_series {b : C.Beacon r} (e : C.AffBasis r I)
    {n : ℕ} {x} (hx : C.AffTied b n x) (i : I) {j : ℕ} (hj : j < n) :
    PowerSeries.coeff j (C.series b e i) = (e.repr x i).coeff j :=
  LogFam.coeff_series C.aff_centered (u.noeth _) e hx i hj

variable [Fintype I]

lemma jet_series (b : C.Beacon r) (e : C.AffBasis r I) (n : ℕ) :
    C.AffTied b n (jet e (C.series b e) n) :=
  LogFam.jet_series C.aff_centered (u.noeth _) b.zeta e n

lemma stencil (b : C.Beacon r) (e : C.AffBasis r I) :
    Nonempty (Stencil (C.chartLog C.aff) (𝟙 (Sp R[X])) e (C.series b e)) :=
  ⟨LogFam.stencil C.center_covers (u.noeth _) b.zeta e⟩

theorem cart_series [IsNoetherianRing R'] [CenterExcision]
    (a : C'.Cart f C) (b : C.Beacon r)
    {e : C.AffBasis r I} {e' : C'.AffBasis r I}
    (he : ∀ j, a.chartPull a.aff _ _ (e j) = e' j) (i : I) :
    C'.series (a.beacon b) e' i = PowerSeries.map f (C.series b e i) :=
  LogFam.series_map C.aff_centered (u.noeth _) C'.aff_centered
    ((u.cart a a.aff).noeth _) (a.chartLog a.aff) f a.aff.mapLog_mapSec
    a.affCenter a.affCenter_square (a.affCenter_zeta _) he i

end UniformChart
end OAI.NumberTheory.Transcendence.MumfordTate.M.NcfLine

namespace OAI.NumberTheory.Transcendence.MumfordTate.M
open LogFam

namespace Stage

variable (S : Stage) {I : Type}

abbrev markCell : Cell S.J := Cube.baseCell _

/-- Series of the marked class in polynomial de Rham coordinates. -/
abbrev series (e : S.C.AffBasis S.r I) : I → PowerSeries ℚ :=
  S.C.series S.beacon e

/-- Good model for Frobenius of an affine measuring frame. The `Stencil`
field supplies the reading property in log de Rham cohomology. -/
structure Modelℓ [Fintype I] (p : ℕ) [Fact p.Prime] (e : S.C.AffBasis S.r I) where
  int : NcfLine S.J S.ι ℤ_[p]
  aff : int.UniformChart int.aff S.markCell
  inv : int.UniformChart int.inv S.markCell
  rat : NcfLine S.J S.ι ℚ_[p]
  cast : rat.Cart (algebraMap ℤ_[p] ℚ_[p]) int
  base : rat.Cart (algebraMap ℚ ℚ_[p]) S.C
  basis : int.AffBasis S.r I
  agrees (i : I) :
    cast.chartPull cast.aff S.markCell S.r (basis i) =
      base.chartPull base.aff S.markCell S.r (e i)
  v : I → PowerSeries ℤ_[p]
  map_v (i : I) :
    PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (v i) =
      PowerSeries.map (algebraMap ℚ ℚ_[p]) (S.series e i)
  stencil : Stencil (int.chartLog int.aff) (𝟙 (Sp ℤ_[p][X])) basis v

end Stage

class MarkerSpread : Prop where
  model (S : Stage) {I : Type} [Fintype I] (e : S.C.AffBasis S.r I) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite,
      letI : Fact (Nat.Prime p) := ⟨p.2⟩
      Nonempty (S.Modelℓ p e)

end OAI.NumberTheory.Transcendence.MumfordTate.M
