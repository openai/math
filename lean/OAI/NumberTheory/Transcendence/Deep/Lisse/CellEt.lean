module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellPBC
import OAI.NumberTheory.Transcendence.Geo.Topos.GermMap

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cell

attribute [local irreducible] Along.pullHet Et.pull Et.post CxSh.sectionCx CxSh.god

universe u

variable {S T V : Scheme.{0}}

abbrev relHet (A : Cell (SFT S)) (R : Type u) [Ring R] (i : ℤ) (x : (EtSite S).pt) : Type _ :=
  (A.bch x.hom).Het R i

structure EtProper (A : Cell (SFT S)) (R : Type u) [Ring R] : Prop where
  proper : ∀ j, IsProper (A.X j).π
  torsion : IsAddTorsion R

variable {A : Cell (SFT S)} {B : Cell (SFT T)} {C : Cell (SFT V)}

theorem etProper_zmod (hp : ∀ j, IsProper (A.X j).π) (n : ℕ) [NeZero n] :
    A.EtProper (ZMod n) :=
  ⟨hp, isOfFinAddOrder_of_finite⟩

theorem EtProper.bch {R : Type*} [Ring R] (h : A.EtProper R) (v : T ⟶ S) :
    (A.bch v).EtProper R where
  proper i := MorphismProperty.of_isPullback ((A.X i).cart v).pb (h.proper i)
  torsion := h.torsion

namespace Along

variable {u : T ⟶ S} {v : V ⟶ T} {f : Along B A u} {x : S.GeomPt}

variable (R : Type u) [Ring R] (i : ℤ)

namespace IsCart

/-- Restrict a cohomology class to a geometric fiber. -/
def germHet (hf : f.IsCart) (t : x.Lift u) : B.Het R i →ₗ[R] A.relHet R i x :=
  (hf.lift (A.bc x.hom) t.hom t.fac).pullHet R i

theorem germHet_pullHet (hf : f.IsCart) (t : x.Lift u) (a) :
    hf.germHet R i t (f.pullHet R i a) = (A.bc x.hom).pullHet R i a := by
  rw [germHet, ← LinearMap.comp_apply, ← pullHet_comp' _ _ _ _ t.fac, lift_comp']


theorem germHet_step (hf : f.IsCart) {w : V ⟶ S} {k : Along C A w} (hk : k.IsCart)
    (s : Along C B v) (hs : s.base ≫ f.base = k.base)
    (t : x.Lift w) (d : x.Lift u) (e : t.hom ≫ v = d.hom) (b) :
    hk.germHet R i t (s.pullHet R i b) = hf.germHet R i d b := by
  rw [germHet, germHet, ← LinearMap.comp_apply, ← pullHet_comp' _ _ _ _ e]
  exact congrArg (fun l : Along _ _ _ => l.pullHet R i b) (hf.hom_ext (by simp [hs]))

theorem germHet_lift (hf : f.IsCart) {w : V ⟶ S} {k : Along C A w} (hk : k.IsCart)
    (e : v ≫ u = w) (t : x.Lift w) (b) :
    hk.germHet R i t ((hf.lift k v e).pullHet R i b) =
      hf.germHet R i (t.post v e) b :=
  hf.germHet_step R i hk _ (by simp) _ _ rfl b

theorem bijective_germHet_of_iso (hf : f.IsCart) (t : x.Lift u) [IsIso t.hom] :
    Function.Bijective (hf.germHet R i t) :=
  (hf.isCart_lift (A.isCart_bc _) _ _).bijective_pullHet R i

end IsCart

def IsCart.stalkHet {D : Cell (SFT (Sp x.Ω))} {g : Along D A x.hom} (hg : g.IsCart) :
    D.Het R i ≃ₗ[R] A.relHet R i x :=
  let t : x.Lift x.hom := ⟨𝟙 _, Category.id_comp _⟩
  have : IsIso t.hom := inferInstanceAs (IsIso (𝟙 (Sp x.Ω)))
  LinearEquiv.ofBijective (hg.germHet R i t) (hg.bijective_germHet_of_iso R i t)

theorem IsCart.stalkHet_pull {D : Cell (SFT (Sp x.Ω))} {g : Along D A x.hom}
    (hg : g.IsCart) (hf : f.IsCart) (t : x.Lift u)
    (s : Along D B t.hom) (hs : s.base ≫ f.base = g.base) (b) :
    hg.stalkHet R i (s.pullHet R i b) = hf.germHet R i t b :=
  hf.germHet_step R i hg s hs _ t (Category.id_comp _) b

/-- Along on the fiber. -/
def onFiber (f : Along B A u) (y : T.GeomPt) :
    Along (B.bch y.hom) (A.bch (y.push u).hom) (𝟙 _) :=
  (A.isCart_bc _).lift ((B.bc _).comp f) _ (Category.id_comp _)

@[reassoc (attr := simp)]
theorem onFiber_base (f : Along B A u) (y : T.GeomPt) :
    (f.onFiber y).base ≫ (A.bc (y.hom ≫ u)).base =
      (B.bc y.hom).base ≫ f.base := by
  simp [onFiber]

def fiberHet (f : Along B A u) (y : T.GeomPt) :
    A.relHet R i (y.push u) →ₗ[R] B.relHet R i y :=
  (f.onFiber y).pullHet R i

theorem IsCart.onFiber_cart (hf : f.IsCart) (y : T.GeomPt) : (f.onFiber y).IsCart :=
  (A.isCart_bc _).isCart_lift ((B.isCart_bc _).comp hf) _ _

theorem IsCart.bijective_fiberHet (hf : f.IsCart) (y : T.GeomPt) :
    Function.Bijective (f.fiberHet R i y) :=
  (hf.onFiber_cart y).bijective_pullHet R i

theorem fiberHet_germ (f : Along B A u) (y : T.GeomPt)
    {W : Scheme.{0}} {D : Cell (SFT W)} {w : W ⟶ S} {l : V ⟶ W}
    {g : Along D A w} (hg : g.IsCart) {k : Along C B v} (hk : k.IsCart)
    (s : Along C D l) (hs : s.base ≫ g.base = k.base ≫ f.base)
    (t : y.Lift v) (d : (y.push u).Lift w) (he : t.hom ≫ l = d.hom) (a) :
    f.fiberHet R i y (hg.germHet R i d a) = hk.germHet R i t (s.pullHet R i a) := by
  rw [fiberHet, IsCart.germHet, IsCart.germHet,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← pullHet_comp' _ _ _ _ he, ← pullHet_comp' _ _ _ _ (Category.id_comp _)]
  exact congrArg (fun r : Along _ _ _ => r.pullHet R i a) (hg.hom_ext (by simp [hs]))

theorem IsCart.fiberHet_germHet (hf : f.IsCart) (y : T.GeomPt) (b) :
    f.fiberHet R i y (hf.germHet R i (y.taut u) b) = (B.bc y.hom).pullHet R i b := by
  rw [fiberHet, germHet, ← LinearMap.comp_apply,
    ← pullHet_comp' _ _ _ _ (Category.id_comp _)]
  exact congrArg (fun r : Along _ _ _ => r.pullHet R i b) (hf.hom_ext (by simp))

theorem fiberHet_stalk (f : Along B A u) (y : T.GeomPt)
    {X Y : Cell (SFT (Sp y.Ω))}
    {g : Along X A (y.push u).hom} (hg : g.IsCart)
    {k : Along Y B y.hom} (hk : k.IsCart)
    (s : Along Y X (𝟙 _)) (hs : s.base ≫ g.base = k.base ≫ f.base) (a) :
    f.fiberHet R i y (hg.stalkHet R i a) = hk.stalkHet R i (s.pullHet R i a) :=
  f.fiberHet_germ R i y hg hk s hs _ _ (Category.id_comp _) a

end Along

variable {R : Type u} [Ring R] {i : ℤ}

/-- Coherent family of fiber classes from a total class over a chart. -/
def chartHet (U : S.EtChart) (a : (A.bch U.hom).Het R i) :
    (EtSite S).Fam (A.relHet R i) U :=
  fun _ t => (A.isCart_bc _).germHet R i t a

namespace EtProper

variable (h : A.EtProper R) [EtCellPBC.{u}]

include h

theorem germ_surj {x : S.GeomPt} (b : A.relHet R i x) :
    ∃ (U : S.EtChart) (t : x.Lift U.hom) (a : (A.bch U.hom).Het R i),
      chartHet U a x t = b := by
  obtain ⟨D, _, g, _, y, e, a, he⟩ := EtCellPBC.spread (A.isCart_bc x.hom) h.proper h.torsion b
  exact ⟨.of g, ⟨y, e⟩, a, he⟩

set_option backward.isDefEq.respectTransparency.types false in
def basis (i : ℤ) : Sheets.Basis (A.relHet R i) where
  Basic {U} s := ∃ a, s = chartHet U a
  res {U V} f := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, funext fun _ => funext fun t =>
      ((A.isCart_bc _).germHet_lift R i (A.isCart_bc _) f.w t a).symm⟩
  exists_basic b := by
    obtain ⟨U, t, a, rfl⟩ := h.germ_surj b
    exact ⟨U, t, _, ⟨a, rfl⟩, rfl⟩
  local_eq {U} := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ x t he
    obtain ⟨D, _, g, _, y, e, hab⟩ := EtCellPBC.spread_eq
      ((A.isCart_bc _).isCart_lift (A.isCart_bc x.hom) t.hom t.fac)
      (h.bch _).proper h.torsion he
    let W := U.join (Scheme.EtChart.of g)
    let r : x.Lift W.hom := ⟨y, by change y ≫ g ≫ _ = _; rw [← Category.assoc, e, t.fac]⟩
    refine ⟨W, r, U.joinHom _, OverPoint.Lift.ext e, fun q z => ?_⟩
    let hk := ((A.bch U.hom).isCart_bc g).comp (A.isCart_bc U.hom)
    have hz c := (A.isCart_bc U.hom).germHet_step R i hk ((A.bch _).bc g)
      (by simp) z (z.post g rfl) rfl c
    exact (hz a).symm.trans ((congrArg (hk.germHet R i z) hab).trans (hz b))

def sheets (i : ℤ) : Sheets (A.relHet R i) :=
  (h.basis i).generate

theorem chart_good (U : S.EtChart) (a : (A.bch U.hom).Het R i) :
    (h.sheets i).Good (chartHet U a) :=
  (h.basis i).good ⟨a, rfl⟩

instance additive (i : ℤ) : (h.sheets i).Additive where
  zero U :=
    (h.chart_good U 0).congr (fun _ t => map_zero ((A.isCart_bc _).germHet R i t))
  add := (h.basis i).map₂ (h.basis i) (by
    rintro U _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact (h.chart_good U (a+b)).congr fun _ t =>
      map_add ((A.isCart_bc _).germHet R i t) a b)
  neg := (h.basis i).map (by
    rintro U _ ⟨a, rfl⟩
    exact (h.chart_good U (-a)).congr fun _ t =>
      map_neg ((A.isCart_bc _).germHet R i t) a)

theorem map_smul (i : ℤ) (c : R) :
    (h.sheets i).Map (h.sheets i) (fun _ => (c • ·)) :=
  (h.basis i).map (by
    rintro U _ ⟨a, rfl⟩
    exact (h.chart_good U (c • a)).congr fun _ t =>
      ((A.isCart_bc _).germHet R i t).map_smul c a)

universe v

theorem map_postEX {R' : Type v} [Ring R'] [EtCellPBC.{v}] (h' : A.EtProper R')
    (i : ℤ) (α : R →+ R') :
    (h.sheets i).Map (h'.sheets i)
      (fun x => (A.bch x.hom).postEX (SFT.forget _) i α) :=
  (h.basis i).map (by
    rintro U _ ⟨a, rfl⟩
    exact (h'.chart_good U ((A.bch _).postEX (SFT.forget _) i α a)).congr fun _ _ =>
      (Along.postEX_pullHet R i α _ a).symm)

/-- Class on the total cell restricts to a section. -/
theorem global (a : A.Het R i) :
    (h.sheets i).Global (fun x => (A.bc x.hom).pullHet R i a) :=
  fun U => (h.chart_good U ((A.bc _).pullHet R i a)).congr fun _ t =>
    (A.isCart_bc _).germHet_pullHet R i t a

theorem map (h' : B.EtProper R) (i : ℤ) {u : T ⟶ S} (f : Along B A u) :
    ((EtSite.map u).pullSheets (h.sheets i)).Map (h'.sheets i)
      (fun y => f.fiberHet R i y) := by
  apply Geom.from_pull_generate (h.basis i)
  rintro U _ ⟨a, rfl⟩
  apply OverSite.from_over
  intro V l sq
  let s := (A.isCart_bc _).lift ((B.bc _).comp f) l sq.w
  exact (h'.chart_good V (s.pullHet R i a)).congr fun y t =>
    (f.fiberHet_germ R i y (A.isCart_bc _) (B.isCart_bc _) s (by simp [s])
      t (t.map sq) rfl a).symm

theorem global_bch (u : T ⟶ S) (b : (A.bch u).Het R i) :
    ((EtSite.map u).pullSheets (h.sheets i)).Global
      (fun y => (A.isCart_bc u).germHet R i (y.taut u) b) :=
  fun U =>
    (h.map (h.bch u) i (A.bc u)).reflect
      (fun y => ((A.isCart_bc u).bijective_fiberHet R i y).injective)
      (((h.bch u).global b U).congr
        (fun y _ => ((A.isCart_bc u).fiberHet_germHet R i y b).symm))

end EtProper

theorem Along.IsCart.global_germHet [EtCellPBC.{u}] {u : T ⟶ S} {f : Along B A u}
    (hf : f.IsCart) (h : A.EtProper R) (b : B.Het R i) :
    ((EtSite.map u).pullSheets (h.sheets i)).Global
      (fun y => hf.germHet R i (y.taut u) b) := by
  let s := hf.lift (A.bc u) (𝟙 _) (Category.id_comp _)
  exact fun U =>
    (h.global_bch u (s.pullHet R i b) U).congr fun y _ =>
      hf.germHet_step R i (A.isCart_bc u) s (by simp [s]) (y.taut u) (y.taut u)
        (Category.comp_id _) b

end OAI.NumberTheory.Transcendence.Cell
