module

public import OAI.NumberTheory.Vojta.Unbounded.RamificationMean
public import OAI.NumberTheory.Vojta.Geometry.Counting.TruncatedCount

/-!
# Count plus charge under field extension

Main, lines 4765–4784.
-/

public section

open OAI.NumberTheory.Transcendence.Arith CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry

namespace OAI.NumberTheory.Vojta.Unbounded.Truncated

variable {K : Type} [Field K] [NumberField K]
  {X : Scheme.{0}} {π : X ⟶ Sp K}
  (M : ReductionModel π)
  {L E : Type} [Field L] [NumberField L] [Field E] [NumberField E]

/-- Contacts persist above. -/
lemma contact_map {D : Set X} {x : X.pt L} (f : L →+* E) (w : FinPlace E)
    (h : M.contact D x (w.comap f)) : M.contact D (x.map f) w := by
  let v := w.comap f
  let g := (f.comp (finRing v).subtype).codRestrict (finRing w) (by
    intro b
    rw [mem_finRing, RingHom.comp_apply, ← FinPlace.abv_comap]
    exact (mem_finRing ..).mp b.property)
  have : IsLocalHom g := by
    constructor
    intro a
    rw [val_unit, val_unit]
    exact fun h => (w.abv_comap f a : v.abv a = _).symm ▸ h
  obtain ⟨hw, y, hy, hy'⟩ := h
  refine ⟨?_, y.map g, ?_, ?_⟩
  · rw [Scheme.pt.pt_map, Sp.toRingHom_map, FinPlace.comap_comp]
    exact hw
  · rw [Scheme.pt.map_map,
      show (finRing w).subtype.comp g = f.comp (finRing v).subtype from rfl,
      ← Scheme.pt.map_map, hy, Scheme.pt.pt_map]
  · rw [Scheme.pt.support_map]
    exact hy'

lemma hasMean_localCount (C : CountSpec) {D : Set X} (hD : IsClosed D)
    (x : X.pt L) (hx : x.support ∉ D) :
    Gauge.HasMean (M.localCount D x) (M.count D x) :=
  ⟨C.finite_local M hD x hx, (M.count_eq_mean D x).symm⟩

/-- Field extension can only increase the reduced count plus relative ramification. -/
lemma count_add_charge_le (C : CountSpec) (F : Type) [Field F] [NumberField F]
    (E : Type) [Field E] [NumberField E]
    [Algebra F L] [Algebra L E] [Algebra F E] [IsScalarTower F L E]
    {D : Set X} (hD : IsClosed D) (x : X.pt L) (hx : x.support ∉ D) :
    M.count D x + charge F L ≤ M.count D (x.map (algebraMap L E)) + charge F E := by
  refine add_charge_le F L E (hasMean_localCount M C hD x hx)
    (hasMean_localCount M C hD _ (by rwa [Scheme.pt.support_map])) ?_
  rintro (_|w)
  · exact le_add_of_nonneg_right (localCharge_nonneg L _)
  rw [Place.comap_fin, ReductionModel.localCount]
  split_ifs with h
  · rw [ReductionModel.localCount, ite_eq_left (contact_map M _ w h), localCharge, Place.comap_fin,
      ArithmeticJacobian.step_eq_log, ArithmeticJacobian.step_eq_log, add_sub_cancel]
  · exact add_nonneg (M.localCount_nonneg ..) (localCharge_nonneg ..)

end OAI.NumberTheory.Vojta.Unbounded.Truncated
