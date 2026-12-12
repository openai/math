module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.LogCenters

/-!
# A fixed ground ring on valuation sites

A `ValBase X B` records that the diagram of pairs X is over the
base ring B (the pair of schemes maps to the identity of Spec B).
It induces in particular a constant base ring map to the small
valuation rings. We provide the log chart from B with trivial log,
and compatibility lemmas with the charts on models pulled back
along centers.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep

variable {I J : Type*} [Category* I] [Category* J]
variable {A B : Type} [CommRing A] [CommRing B]
variable {X Y : PairScheme}

abbrev ValBase (G : J ⥤ PairScheme) (B : Type) [CommRing B] :=
  G ⋙ Arrow.rightFunc ⟶ (Functor.const J).obj (Sp B)

namespace ValSite

@[implicit_reducible]
def smallChart (u : X.right ⟶ Sp B) :
    PLRingSh.Chart (Prelog.units B).bundle (scalePL X .small) where
  stalk p := (Prelog.unitsHom (logScale_isLog X .small p) (smallConst u p)).bundle
  global_ring a := (smallConst u).good.global (Sheets.global_const _ a)
  global_map m U :=
    (logScale_isLog X .small).good_unit
      (s := fun p _ => Units.map (smallConst u p).toMonoidHom m)
      ((smallConst u).good (Sheets.global_const _ (Units.val m) U))

lemma smallChart_ring (u : X.right ⟶ Sp B) (b : B) (p : ValPoint X) :
    (smallChart u).ring b p = smallConst u p b := rfl

lemma natural_smallChart (f : X ⟶ Y) (u : X.right ⟶ Sp A) (v : Y.right ⟶ Sp B)
    (i : B →+* A) (w : f.right ≫ v = u ≫ Sp.map i) :
    (smallChart v).post ((valPL .small).move f) =
      (smallChart u).pre (Prelog.unitsMap i).bundle :=
  PLRingSh.Chart.ext_of_inj (logScale_injective X .small)
    (fun b => funext fun p => natural_smallConst f u v i w p b)

lemma pull_smallChart (f : X ⟶ Y) (v : Y.right ⟶ Sp B) :
    (smallChart v).post ((valPL .small).move f) = smallChart (f.right ≫ v) :=
  PLRingSh.Chart.ext_of_inj (logScale_injective X .small) (fun b =>
    funext fun p => natural_smallConst f _ _ (RingHom.id B) (by simp) p b)

lemma smallChart_pre (u : X.right ⟶ Sp A) (i : B →+* A) :
    smallChart (u ≫ Sp.map i) = (smallChart u).pre (Prelog.unitsMap i).bundle :=
  PLRingSh.Chart.ext_of_inj (logScale_injective X .small) (fun b => funext fun p => by
    change (((u ≫ Sp.map i).pt (ValPoint.smallPt p)).toRingHom) b = _
    rw [Scheme.pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt]
    rfl)

end ValSite

open ValSite

lemma HasLogCenter.post_chart {M : LogSch} {j : X.left ⟶ M.X} (h : HasLogCenter X .small M j)
    (u : X.right ⟶ Sp B) (c : LogSch.Chart (Prelog.units B).bundle M)
    (w : j ≫ c.geom = X.hom ≫ u) :
    c.post h.pl = smallChart u := by
  refine PLRingSh.Chart.ext_of_inj (logScale_injective X .small) (fun b => funext fun p => ?_)
  change h.ringMap.rawMap (c.ring b) p = _
  rw [← c.spCoord_geom]
  exact h.base_small_raw c.geom u w p b

lemma HasLogCenter.natural_chart {M : LogSch} {j : X.left ⟶ M.X} (h : HasLogCenter X .small M j)
    (u : X.right ⟶ Sp A) (c : LogSch.Chart (Prelog.units B).bundle M)
    (i : B →+* A) (w : j ≫ c.geom = X.hom ≫ u ≫ Sp.map i) :
    c.post h.pl = (smallChart u).pre (Prelog.unitsMap i).bundle :=
  (h.post_chart (u ≫ Sp.map i) c w).trans (smallChart_pre u i)

variable {G H : J ⥤ PairScheme}

namespace ValBase

def mk (u : ∀ i, (G.obj i).right ⟶ Sp B)
    (w : ∀ {i j} (f : i ⟶ j), (G.map f).right ≫ u j = u i) : ValBase G B where
  app := u
  naturality _ _ f := (w f).trans (Category.comp_id _).symm

abbrev π (u : ValBase G B) (i : J) : (G.obj i).right ⟶ Sp B :=
  NatTrans.app u i

lemma comm (u : ValBase G B) {i j} (f : i ⟶ j) : (G.map f).right ≫ u.π j = u.π i :=
  (NatTrans.naturality u f).trans (Category.comp_id _)

lemma ext {u v : ValBase G B} (h : ∀ i, u.π i = v.π i) : u = v :=
  NatTrans.ext (funext h)

@[simp] lemma mk_π (u : ∀ i, (G.obj i).right ⟶ Sp B) (w) (i) : (mk u w).π i = u i := rfl

def pre (u : ValBase G A) (σ : B →+* A) : ValBase G B :=
  u ≫ (Functor.const _).map (Sp.map σ)

def pull (v : ValBase H B) (η : G ⟶ H) : ValBase G B :=
  Functor.whiskerRight η Arrow.rightFunc ≫ v

def reindex (u : ValBase G B) (F : I ⥤ J) : ValBase (F ⋙ G) B :=
  Functor.whiskerLeft F u

@[simp] lemma pre_π (u : ValBase G A) (σ : B →+* A) (i) :
    (u.pre σ).π i = u.π i ≫ Sp.map σ := rfl

@[simp] lemma pull_π (v : ValBase H B) (η : G ⟶ H) (i) :
    (v.pull η).π i = (η.app i).right ≫ v.π i := rfl

@[simp] lemma reindex_π (u : ValBase G B) (F : I ⥤ J) (i) :
    (u.reindex F).π i = u.π (F.obj i) := rfl

@[simp] lemma pre_id (u : ValBase G B) : u.pre (.id B) = u :=
  ext (by simp)

@[simp] lemma pull_id (u : ValBase G B) : u.pull (𝟙 G) = u :=
  ext (by simp)

lemma pre_comp {C : Type} [CommRing C] (u : ValBase G A) (σ : B →+* A) (τ : C →+* B) :
    u.pre (σ.comp τ) = (u.pre σ).pre τ :=
  ext (by simp [Sp.map_comp])

lemma pull_comp {K : J ⥤ PairScheme} (v : ValBase K B) (η : G ⟶ H) (ε : H ⟶ K) :
    v.pull (η ≫ ε) = (v.pull ε).pull η :=
  ext (by simp)

lemma pre_pull (v : ValBase H A) (σ : B →+* A) (η : G ⟶ H) :
    (v.pre σ).pull η = (v.pull η).pre σ :=
  ext (by simp)

lemma reindex_pull {F F' : I ⥤ J} (u : ValBase G B) (ε : F ⟶ F') :
    (u.reindex F').pull (Functor.whiskerRight ε G) = u.reindex F :=
  ext (fun i => u.comm (ε.app i))

@[implicit_reducible]
def chart (u : ValBase G B) :
    PLRingCoeffs.Chart (Prelog.units B).bundle ((valPL .small).reindex G) where
  app i := smallChart (u.π i)
  naturality {_ j} f :=
    (pull_smallChart (G.map f) (u.π j)).trans (congrArg smallChart (u.comm f))

lemma chart_app (u : ValBase G B) (i) : u.chart.app i = smallChart (u.π i) := rfl

lemma pre_chart (u : ValBase G A) (σ : B →+* A) :
    (u.pre σ).chart = u.chart.pre (Prelog.unitsMap σ).bundle :=
  PLRingCoeffs.Chart.ext (funext fun i => smallChart_pre (u.π i) σ)

lemma pull_chart (v : ValBase H B) (η : G ⟶ H) :
    (v.pull η).chart = v.chart.post ((valPL .small).preMap η) :=
  PLRingCoeffs.Chart.ext (funext fun i => (pull_smallChart (η.app i) (v.π i)).symm)

lemma reindex_chart (u : ValBase G B) (F : I ⥤ J) :
    (u.reindex F).chart = u.chart.reindex F := rfl

lemma natural_chart (u : ValBase G A) (v : ValBase H B) (η : G ⟶ H) (σ : B →+* A)
    (w : ∀ i, (η.app i).right ≫ v.π i = u.π i ≫ Sp.map σ) :
    v.chart.post ((valPL .small).preMap η) = u.chart.pre (Prelog.unitsMap σ).bundle := by
  have e : v.pull η = u.pre σ := ext w
  rw [← pull_chart, e, pre_chart]

end ValBase

namespace LogCenters

variable {M : J ⥤ LogSch}

lemma post_chart (c : LogCenters G .small M)
    (u : ValBase G B) (d : LogSch.DChart (Prelog.units B).bundle M)
    (w : ∀ i, c.inc i ≫ (d.app i).geom = (G.obj i).hom ≫ u.π i) :
    d.post c.pl = u.chart :=
  PLRingCoeffs.Chart.ext (funext fun i => (c.has i).post_chart _ _ (w i))

lemma natural_chart (c : LogCenters G .small M)
    (u : ValBase G A) (d : LogSch.DChart (Prelog.units B).bundle M)
    (σ : B →+* A)
    (w : ∀ i, c.inc i ≫ (d.app i).geom = (G.obj i).hom ≫ u.π i ≫ Sp.map σ) :
    d.post c.pl = u.chart.pre (Prelog.unitsMap σ).bundle :=
  (c.post_chart (u.pre σ) d w).trans (u.pre_chart σ)

end LogCenters
end OAI.NumberTheory.Transcendence.Deep
