module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Hodge
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
public import OAI.NumberTheory.Transcendence.Geo.Log.ComparisonSpec
import OAI.NumberTheory.Transcendence.Geo.Along.HBC

/-!
# Compatibility of F and realization

Period pullback of F, functoriality, effectivity. Then define the holomorphic
model of the filtered complex and identify F as the filtration induced by that
complex. Node `AnalyticFiltered` records that the *filtered realization map*
becomes an isomorphism in cohomology after extending scalars.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Analytic DiffSpace
attribute [local irreducible]
  derived sections into
  derivedF sectionsF incF leF intoF incΓF leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar Geo.compareMap
  SnPair.holSpace SnPair.Hom.holMap SnPair.holScalar
  SnPair.holCompare SnPair.holJ SnPair.holForget
  Deligne.extend
  Cx.Hom.H Cell.coh

attribute [local implicit_reducible] SnPair.openF
attribute [local instance] Cx.ScalarF.comp'

variable {K L : Type} [Field K] [Field L]

namespace Cell
open Geo

variable (X : Cell (SchFT K)) (s : K →+* ℂ)

lemma FD_eq_top [LogComparison] [CharZero K] (i : ℤ) {p : ℤ} (h : p ≤ 0) :
    X.FD i p = ⊤ :=
  X.FD_eq_top_of_qiso i LogOpen_qiso h

variable [Comparison]

lemma F_eq_top [LogComparison] (i : ℤ) {p : ℤ} (h : p ≤ 0) :
    X.F s i p = ⊤ := by
  let : CharZero K := s.charZero
  rw [F, FD_eq_top _ _ h, (X.isBC_period s i).spanMap_top]

variable {i j p d : ℤ}

lemma period_mem_F_iff (x) :
    X.period s i x ∈ X.F s i p ↔ x ∈ X.FD i p :=
  (X.isBC_period s i).apply_mem_spanMap_iff

lemma shiftB_mem_F (h : d+j=i) (x) :
    X.shiftB (Sp.pt s) ℂ h x ∈ X.F s j p ↔ x ∈ (X.shift d).F s i p := by
  constructor
  · let e := X.shiftB (Sp.pt s) ℂ h
    intro hx
    suffices e.symm (e x) ∈ (X.shift d).F s i p from e.symm_apply_apply x ▸ this
    exact X.maps_F s j (X.shiftD h).symm e.symm.toLinearMap
      (X.period_shiftD_symm s h)
      (fun y hy => (shiftD_mem_FD h _).mp (by simpa)) hx
  · exact fun hx => (X.shift d).maps_F s i (X.shiftD h) (X.shiftB _ _ h).toLinearMap
      (X.period_shiftD s h) (fun _ => (shiftD_mem_FD h _).mpr) hx

variable {X s} {Y : Cell (SchFT K)}

lemma pullB_mem_F (f : X ⟶ Y) {y} (hy : y ∈ Y.F s i p) :
    pullB (Sp.pt s) ℂ i f y ∈ X.F s i p :=
  Y.maps_F s i (pullD i f) (pullB _ _ _ f) (period_pullD s i f)
    (fun _ => pullD_mem_FD f) hy

lemma Along.pullB_mem_F {σ : K →+* L} {t : L →+* ℂ} (h : t.comp σ = s)
    {Z : Cell (SchFT L)} (f : Along Z X (Sp.map σ))
    {x} (hx : x ∈ X.F s i p) :
    f.pullB ℂ i (hol_pt_comp h) x ∈ Z.F t i p :=
  X.maps_F s i (f.pullD i) (f.pullB ℂ i (hol_pt_comp h)) (f.period_pullD i h)
    (fun _ => f.pullD_mem_FD) hx

lemma δB_mem_F (f : X ⟶ Y) (h : i+1=j) {x} (hx : x ∈ X.F s i p) :
    δB (Sp.pt s) ℂ f h x ∈ (cone f).F s j p :=
  X.maps_F s i (δD f h) (δB _ _ f h) (period_δD s f h)
    (fun _ => δD_mem_FD f h) hx

end Cell

namespace Geo
open Deligne

variable (s : K →+* ℂ) (p : ℤ)

section
attribute [local irreducible] extendMap
attribute [local semireducible]
  dR dRF dRScalar dRFScalar dRinc dRFunit
  holExt holExtScalar holRealize holUnit
attribute [local implicit_reducible] dR dRScalar dRF dRFScalar holExt holExtScalar

def holFil : (SchFT K)ᵒᵖ ⥤ Cx.{1} :=
  extend (LogHolF s p)

attribute [local implicit_reducible] holFil

@[implicit_reducible]
def holFilScalar : Cx.ScalarF ℂ (holFil s p) :=
  inferInstanceAs (Cx.ScalarF ℂ (extend (LogHolF s p)))

instance : Cx.ScalarF ℂ (holFil s p) := holFilScalar s p

def holFilInc : Cx.NatX (holFil s p) (holExt s) :=
  extendMap ((LogHolOpen s).comp (LogHolinc s p))

lemma holFilInc_linear : (holFilInc s p).Linear ℂ :=
  extendMap_linear fun _ => (logHolOpen_linear _ s _).comp (LogHolinc_linear s p _)

def holFilRealize : Cx.NatX (dRF K p) (holFil s p) :=
  extendMap (logsToHol (derivedF p) s)

def holFilUnit : Cx.NatX (LogHolF s p) (restrictBasis (holFil s p)) :=
  Deligne.unit (LogHolF s p)

lemma holFilUnit_linear : (holFilUnit s p).Linear ℂ :=
  unit_linear _

lemma holFilInc_unit :
    (restrictMap (holFilInc s p)).comp (holFilUnit s p) =
      (restrictMap (holUnit s)).comp ((LogHolOpen s).comp (LogHolinc s p)) := by
  rw [holFilUnit, holFilInc, unit_naturality, holUnit, restrict_fullUnit]

lemma holFilRealize_unit :
    (restrictMap (holFilRealize s p)).comp (dRFunit K p) =
      (holFilUnit s p).comp (logsToHol (derivedF p) s) :=
  unit_naturality _

lemma holFilRealize_inc :
    (holFilInc s p).comp (holFilRealize s p) =
      (holRealize s).comp (dRinc K p) := by
  rw [holFilInc, holFilRealize, holRealize, dRinc, ← extendMap_comp, ← extendMap_comp,
    Cx.NatX.comp_assoc, LogHolinc, ← logHolMap_compare, ← Cx.NatX.comp_assoc]
  change extendMap (((LogHolOpen s).comp (LogtoHol s)).comp (Loginc K p)) = _
  rw [LogtoHol_open, Cx.NatX.comp_assoc]

end

attribute [irreducible] holFil holFilScalar holFilUnit holFilInc holFilRealize

class AnalyticFiltered : Prop extends Comparison, LogComparison where
  openQ {K : Type} [Field K] (s : K →+* ℂ) : (LogHolOpen s).Qiso
  realizeF {K : Type} [Field K] (s : K →+* ℂ) (p : ℤ) : (holFilRealize s p).HBC s

lemma qiso_LogHolOpen [AnalyticFiltered] : (LogHolOpen s).Qiso :=
  AnalyticFiltered.openQ s

lemma hbc_holFilRealize [AnalyticFiltered] : (holFilRealize s p).HBC s :=
  AnalyticFiltered.realizeF s p

end Geo

namespace Cell
open Geo

variable (X : Cell (SchFT K)) (s : K →+* ℂ) (i p : ℤ)

def incHol : (X.coh (holFil s p)).H i →ₗ[ℂ] (X.coh (holExt s)).H i :=
  (X.cohNat (holFilInc s p)).HLinear (cohNat_linear (holFilInc_linear s p)) i

variable [AnalyticFiltered]

lemma hbc_cohNat_holFilRealize : (X.cohNat (holFilRealize s p)).HBC s :=
  letI := s.toAlgebra
  (hbc_holFilRealize s p).cohNat X (inferInstanceAs (Module.Flat K ℂ))

lemma map_F_holBet : (X.F s i p).map (X.holBet s i) = LinearMap.range (X.incHol s i p) := by
  rw [← Submodule.spanMap_eq_map, F, FD, Submodule.spanMap_spanMap]
  have h := X.hbc_cohNat_holFilRealize s p
  refine IsBC.spanMap_range (f := (X.cohNat _).HSemilinear h.semi i)
    (h.isBC i) fun x => ?_
  exact (X.cohNat_H_square (holFilRealize_inc s p) i x).trans (X.via_period s i _).symm

lemma mem_F_holBet (x) :
    x ∈ X.F s i p ↔ ∃ y, (X.cohNat (holFilInc s p)).H i y = X.holBet s i x := by
  change _ ↔ _ ∈ LinearMap.range (X.incHol s i p)
  rw [← map_F_holBet, ← Submodule.mem_comap,
    Submodule.comap_map_eq_of_injective (X.holBet_bijective s i).injective]

end Cell
end OAI.NumberTheory.Transcendence
