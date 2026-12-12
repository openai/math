module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.CohomologyPresheaf
import OAI.NumberTheory.Transcendence.Geo.Topos.GermMap

/-! # Relative étale cohomology from universally exact stalks -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open AlgebraicGeometry CategoryTheory Cell

attribute [local irreducible] Along.pullHet Et.pull Et.post CxSh.sectionCx CxSh.god

variable {S T : Scheme.{0}} {A : Cell (SFT S)} {B : Cell (SFT T)}

/-- Restriction from the presheaf germ to geometric fiber cohomology
is bijective; universally, i.e., also over any base pullback. -/
structure FiberGerms (A : Cell (SFT S)) : Prop where
  bc_germ {T : Scheme.{0}} {B : Cell (SFT T)} {u : T ⟶ S} {f : Along B A u}
    (hf : f.IsCart) (m : ℕ) [NeZero m] (i : ℤ) (x : T.GeomPt) :
    Function.Bijective (preHetFiber (A := B) (R := ZMod m) (i := i) (x := x))

namespace FiberGerms

variable (h : FiberGerms A)
include h

theorem bc {u : T ⟶ S} {f : Along B A u} (hf : f.IsCart) : FiberGerms B :=
  ⟨fun hr => h.bc_germ (hr.comp hf)⟩

variable (m : ℕ) [NeZero m] (i : ℤ)

theorem bijective (x : S.GeomPt) :
    Function.Bijective (preHetFiber (A := A) (R := ZMod m) (i := i) (x := x)) :=
  h.bc_germ (Along.isCart_id A) m i x

theorem through {x : S.GeomPt} (b : A.relHet (ZMod m) i x) :
    ∃ (U : S.EtChart) (t : x.Lift U.hom) (a : (A.bch U.hom).Het (ZMod m) i),
      chartHet U a x t = b := by
  obtain ⟨s,rfl⟩ := (h.bijective m i x).surjective b
  obtain ⟨U,t,a,rfl⟩ := (EtSite S).germ_surj _ s
  exact ⟨U,t,a,rfl⟩

omit h [NeZero m] in
theorem chart_res {V U : S.EtChart} (g : V ⟶ U)
    (a : (A.bch U.hom).Het (ZMod m) i) (x : S.GeomPt) (t : x.Lift V.hom) :
    chartHet V ((A.chartArrow g).pullHet (ZMod m) i a) x t =
    chartHet U a x ((EtSite S).map g x t) :=
  (A.isCart_bc _).germHet_lift (ZMod m) i (A.isCart_bc _) g.w t a

def basis : Sheets.Basis (A.relHet (ZMod m) i) where
  Basic {U} s := ∃ a, s = chartHet U a
  res f := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,funext fun x => funext fun t => (chart_res m i f a x t).symm⟩
  exists_basic b := by
    obtain ⟨U,t,a,rfl⟩ := h.through m i b
    exact ⟨U,t,_,⟨a,rfl⟩,rfl⟩
  local_eq := by
    rintro U _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ x t he
    obtain ⟨V,r,g,e,hab⟩ := ((EtSite S).germ_eq (A.preHet (ZMod m) i) t a b).mp
      ((h.bijective m i x).injective he)
    exact ⟨V,r,g,e,fun y q => (chart_res m i g a y q).symm.trans
      ((congrArg (fun v => chartHet V v y q) hab).trans (chart_res m i g b y q))⟩

/-- Relative étale cohomology sheaf. -/
def sheets : Sheets (A.relHet (ZMod m) i) :=
  (h.basis m i).generate

theorem chart_good (U : S.EtChart) (a : (A.bch U.hom).Het (ZMod m) i) :
    (h.sheets m i).Good (chartHet U a) :=
  (h.basis m i).good ⟨a,rfl⟩

/-- FiberGerms bijections identify sheaves: map; backward automatic by reflect. -/
theorem associated :
    ((EtSite S).assocSheets (A.preHet (ZMod m) i)).Map (h.sheets m i)
      (fun _ => preHetFiber) :=
  (EtSite S).assoc_map _ (fun U a => h.chart_good m i U a)

instance additive : (h.sheets m i).Additive where
  zero U := (h.chart_good m i U 0).congr fun _ t => map_zero ((A.isCart_bc _).germHet _ i t)
  add := (h.basis m i).map₂ (h.basis m i) (by
    rintro U _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact (h.chart_good m i U (a+b)).congr fun _ t =>
      map_add ((A.isCart_bc _).germHet _ i t) a b)
  neg := (h.basis m i).map (by
    rintro U _ ⟨a,rfl⟩
    exact (h.chart_good m i U (-a)).congr fun _ t =>
      map_neg ((A.isCart_bc _).germHet _ i t) a)

theorem map_smul (c : ZMod m) :
    (h.sheets m i).Map (h.sheets m i) (fun _ => (c • ·)) :=
  (h.basis m i).map (by
    rintro U _ ⟨a,rfl⟩
    exact (h.chart_good m i U (c • a)).congr fun _ t =>
      ((A.isCart_bc _).germHet _ i t).map_smul c a)

theorem map_postEX {n : ℕ} [NeZero n] (α : ZMod m →+ ZMod n) :
    (h.sheets m i).Map (h.sheets n i)
      (fun x => (A.bch x.hom).postEX (SFT.forget _) i α) :=
  (h.basis m i).map (by
    rintro U _ ⟨a,rfl⟩
    exact (h.chart_good n i U ((A.bch _).postEX (SFT.forget _) i α a)).congr fun _ _ =>
      (Along.postEX_pullHet _ i α _ a).symm)

theorem map (h' : FiberGerms B) {u : T ⟶ S} (f : Along B A u) :
    ((EtSite.map u).pullSheets (h.sheets m i)).Map (h'.sheets m i)
      (fun y => f.fiberHet (ZMod m) i y) := by
  apply Geom.from_pull_generate (h.basis m i)
  rintro U _ ⟨a,rfl⟩
  apply OverSite.from_over
  intro V l sq
  let s := (A.isCart_bc _).lift ((B.bc _).comp f) l sq.w
  exact (h'.chart_good m i V (s.pullHet _ i a)).congr fun y t =>
    (f.fiberHet_germ _ i y (A.isCart_bc _) (B.isCart_bc _) s (by simp [s])
      t (t.map sq) rfl a).symm

theorem global (a : A.Het (ZMod m) i) :
    (h.sheets m i).Global (fun x => (A.bc x.hom).pullHet (ZMod m) i a) :=
  fun U => (h.chart_good m i U ((A.bc _).pullHet _ i a)).congr fun _ t =>
    (A.isCart_bc _).germHet_pullHet _ i t a

/-- A total class over a test scheme gives a section of the pulled back sheaf. -/
theorem global_bc {u : T ⟶ S} {f : Along B A u} (hf : f.IsCart)
    (b : B.Het (ZMod m) i) :
    ((EtSite.map u).pullSheets (h.sheets m i)).Global
      (fun y => hf.germHet (ZMod m) i (y.taut u) b) :=
  fun U =>
    (h.map m i (h.bc hf) f).reflect
      (fun y => (hf.bijective_fiberHet (ZMod m) i y).injective)
      (((h.bc hf).global m i b U).congr
        (fun y _ => (hf.fiberHet_germHet (ZMod m) i y b).symm))

end FiberGerms

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
