module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkChart
public import OAI.NumberTheory.Transcendence.Geo.Along.Naive

/-!
# The logarithmic de Rham bundle on a measuring stage

Specialization of its sections to ordinary fibers, and base change.
We also use a module `Total` of sections over the ordinary locus,
for changes of frame between the two charts.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M
open LogFam LogSch

attribute [local irreducible] DiffSpace.derived space Map.space spaceScalar drScalar DR DMap.hcell

/-! ## Specialization to an ordinary base

General version to facilitate changes of models. -/

namespace NcfLine

variable {R R' : Type} [CommRing R] [CommRing R']
variable {J : Type} [SmallCategory J] {ι : Type} [Fintype ι]
variable (C : NcfLine J ι R) (c : MeasuringChart C.s C.D)
variable {A B : Type} [CommRing A] [CommRing B]
variable {F : J ⥤ SchFT A} {G : J ⥤ SchFT B}
variable {v : R[X] →+* A}

lemma notMem_baseIdeal (hv : IsUnit (v c.d)) (x) :
    Sp.map v x ∉ c.baseIdeal.support := by
  rw [MeasuringChart.baseIdeal]
  intro h
  rw [Sp.mem_support_ideal, Ideal.span_singleton_le_iff_mem] at h
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem x.asIdeal h hv)

abbrev meetBase (hv : IsUnit (v c.d)) :=
  ofOneOrd (Sp.map v) (C.notMem_baseIdeal c hv)

abbrev meetLog (a : SFT.CartNat (Sp.map v) F (C.chart c)) (hv : IsUnit (v c.d)) :
    DMap (F ⋙ ofSFT (Sp A)) (C.chartLog c) (C.meetBase c hv) :=
  (C.ncf_chart c).logOrd a (C.notMem_baseIdeal c hv)

/-- Pull to an ordinary affine base where we use naïve cohomology
instead of logarithmic. -/
def meet (a : SFT.CartNat (Sp.map v) F (C.chart c)) (hv : IsUnit (v c.d))
    (W : Cell J) (i : ℤ) :
    C.chartH c W i →ₛₗ[v] (W.map F).HN i :=
  (W.mapN F i).symm.toLinearMap.comp
    { (C.meetLog c a hv).hcell W i with
      map_smul' := (C.meetLog c a hv).hcell_smul v
        ((C.meetBase c hv).mapSec_spScalars v ((Category.comp_id _).trans (Category.id_comp _).symm))
        W i }

lemma meet_isBC (a : SFT.CartNat (Sp.map v) F (C.chart c)) (hv : IsUnit (v c.d))
    {W : Cell J} (u : C.UniformChart c W) (i : ℤ) :
    IsBC v (C.meet c a hv W i) := by
  let : IsIso (𝟙 (Sp A)) := IsIso.id _
  have h := Uniform.isBC (T := units (Sp A)) u (𝟙 (Sp A)) v
    (f := C.meetLog c a hv) ((C.ncf_chart c).logOrd_isBC a _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) i
  exact (IsBC.of_linearEquiv (W.mapN F i).symm).comp h

variable {W : Cell J} {i : ℤ}

lemma mapN_meet (a : SFT.CartNat (Sp.map v) F (C.chart c)) (hv : IsUnit (v c.d))
    (x : C.chartH c W i) :
    W.mapN F i (C.meet c a hv W i x) = (C.meetLog c a hv).hcell W i x :=
  (W.mapN F i).apply_symm_apply _

lemma pullN_meet {u : R[X] →+* B} {g : A →+* B}
    (a : SFT.CartNat (Sp.map v) F (C.chart c)) (hv : IsUnit (v c.d))
    (b : SFT.CartNat (Sp.map u) G (C.chart c)) (hu : IsUnit (u c.d))
    (d : SFT.CartNat (Sp.map g) G F)
    (e : ∀ j, (d.app j).hom ≫ (a.app j).hom = (b.app j).hom)
    (x : C.chartH c W i) :
    (W.cartAlong d).pullN i (C.meet c a hv W i x) =
      C.meet c b hu W i x := by
  apply (W.mapN G i).injective
  rw [Cell.mapN_pull, mapN_meet, mapN_meet]
  rw [DMap.hcell_congr _ ((C.meetLog c a hv).comp d.units)
      (fun j => fromUnits_ext (e j).symm), DMap.hcell_comp]
  unfold DMap.hcell
  rfl

variable {C c} {C' : NcfLine J ι R'} {c' : MeasuringChart C'.s C'.D}
  {f : R →+* R'} {v' : R'[X] →+* A}

lemma Cart.meet_chartPull (d : C'.Cart f C) (hc : c'.Cast f d.hom c)
    (a : SFT.CartNat (Sp.map v) F (C.chart c)) (hv : IsUnit (v c.d))
    (a' : SFT.CartNat (Sp.map v') F (C'.chart c')) (hv' : IsUnit (v' c'.d))
    (e : ∀ j, (a'.app j).hom ≫ ((d.chart hc).app j).hom = (a.app j).hom)
    (x : C.chartH c W i) :
    C'.meet c' a' hv' W i (d.chartPull hc W i x) = C.meet c a hv W i x := by
  apply (W.mapN F i).injective
  rw [mapN_meet, mapN_meet,
    DMap.hcell_congr _ ((d.chartLog hc).comp (C'.meetLog c' a' hv'))
      (fun j => fromUnits_ext (e j).symm), DMap.hcell_comp]
  rfl

end NcfLine

namespace Stage

attribute [local irreducible] NcfLine.meet

variable (S : Stage)

abbrev Bundle (c : S.Chart) := S.C.chartH c S.markCell S.r

abbrev Total := S.atOrdinary.HN S.r

abbrev FreeBC (c : S.Chart) := S.C.UniformChart c S.markCell

variable {c : S.Chart}

/-- Restrict to ordinary locus. -/
abbrev rat (c' : S.Lift c) : S.Bundle c →ₛₗ[c'.map] S.Total :=
  S.C.meet c (S.ordChartCart c') c'.d_unit S.markCell S.r

lemma rat_isBC (c' : S.Lift c) (u : S.FreeBC c) :
    IsBC c'.map (S.rat c') :=
  S.C.meet_isBC c _ _ u _

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

abbrev evaluate (x : A) := eval₂RingHom (algebraMap ℚ A) x

/-- Fiber of the ordinary module. -/
def fiberN (x : A) (hx : S.On x) : S.Total →ₛₗ[S.ev x hx] (S.atPt x).HN S.r :=
  (S.ptOrd x hx).pullN S.r

/-- Fiber from chart, to naïve. -/
abbrev placeN {x t : A} (hx : S.On x) (e : S.At c x t) :
    S.Bundle c →ₛₗ[evaluate t] (S.atPt x).HN S.r :=
  S.C.meet c (S.ptChartCart e) (e.isUnit hx) S.markCell S.r

lemma placeN_isBC {x t : A} (hx : S.On x) (e : S.At c x t) (u : S.FreeBC c) :
    IsBC (evaluate t) (S.placeN hx e) :=
  S.C.meet_isBC c _ _ u _

lemma mono_chartCart (j : S.J) : Mono ((S.C.chartCart c).app j).hom :=
  ((S.C.chartCart c).app j).pb.mono_fst_of_mono

lemma fiberN_rat (c' : S.Lift c) {x t : A} (hx : S.On x) (e : S.At c x t)
    (b : S.Bundle c) :
    S.fiberN x hx (S.rat c' b) = S.placeN hx e b := by
  refine S.C.pullN_meet c (S.ordChartCart c') c'.d_unit (S.ptChartCart e)
    (e.isUnit hx) (S.ptOrdCart x hx) (fun j => ?_) b
  have := S.mono_chartCart (c := c) j
  rw [← cancel_mono ((S.C.chartCart c).app j).hom, Category.assoc]
  calc
    _ = ((S.ptOrdCart x hx).app j).hom ≫ (S.C.ordinaryCart.app j).hom :=
      congrArg (((S.ptOrdCart x hx).app j).hom ≫ ·)
        (SFT.CartNat.factor_hom S.C.ordinaryCart (S.C.chartCart c) _ c'.eq j)
    _ = ((S.fiberCart x).app j).hom :=
      SFT.CartNat.factor_hom (S.fiberCart x) S.C.ordinaryCart _
        (S.C.eval_ord (algebraMap ℚ A) x hx) j
    _ = _ := (SFT.CartNat.factor_hom (S.fiberCart x) (S.C.chartCart c) _ e j).symm

lemma change_placeN {x t : A} {y u : B} (g : A →+* B) (eq : g x = y)
    (hx : S.On x) (hy : S.On y) (e : S.At c x t) (f : S.At c y u) (b : S.Bundle c) :
    (S.change g eq).pullN S.r (S.placeN hx e b) = S.placeN hy f b := by
  refine S.C.pullN_meet c (S.ptChartCart e) (e.isUnit hx) (S.ptChartCart f)
    (f.isUnit hy) (S.changeCart g eq) (fun j => ?_) b
  have := S.mono_chartCart (c := c) j
  rw [← cancel_mono ((S.C.chartCart c).app j).hom, Category.assoc]
  calc
    _ = ((S.changeCart g eq).app j).hom ≫ ((S.fiberCart x).app j).hom :=
      congrArg (((S.changeCart g eq).app j).hom ≫ ·)
        (SFT.CartNat.factor_hom (S.fiberCart x) (S.C.chartCart c) _ e j)
    _ = ((S.fiberCart y).app j).hom :=
      SFT.CartNat.factor_hom (S.fiberCart y) (S.fiberCart x) (Sp.map g)
        (by rw [MeasuringChart.map_place,
          show g.comp (algebraMap ℚ A) = algebraMap ℚ B from Subsingleton.elim .., eq]) j
    _ = _ := (SFT.CartNat.factor_hom (S.fiberCart y) (S.C.chartCart c) _ f j).symm

lemma change_fiberN {x : A} {y : B} (g : A →+* B) (eq : g x = y)
    (hx : S.On x) (hy : S.On y) (b : S.Total) :
    (S.change g eq).pullN S.r (S.fiberN x hx b) = S.fiberN y hy b := by
  rw [fiberN, fiberN, ← S.change_ord g eq hx hy, Cell.Along.pullN_comp']

lemma fiberN_isBC (x : A) (hx : S.On x) (u : S.FreeBC S.C.aff) :
    IsBC (S.ev x hx) (S.fiberN x hx) := by
  apply (S.rat_isBC S.first u).of_comp
  rw [(S.at_aff x).map_eq S.first hx]
  simp_rw [S.fiberN_rat S.first hx (S.at_aff x)]
  exact S.placeN_isBC hx _ u

/-- Specialization to naïve. -/
abbrev specializeN (x : A) (hx : S.On x) :
    S.Bundle S.C.aff →ₛₗ[evaluate x] (S.atPt x).HN S.r :=
  S.placeN hx (S.at_aff x)

end Stage
end OAI.NumberTheory.Transcendence.MumfordTate.M
