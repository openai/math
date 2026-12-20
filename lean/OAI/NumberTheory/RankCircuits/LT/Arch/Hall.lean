module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Loc
public import OAI.NumberTheory.RankCircuits.LT.Arch.Theatre
public import OAI.NumberTheory.RankCircuits.LT.Amp.Routes

/-!
# Archimedean amplitudes on adeles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

open Arch Amp
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Knob
variable (h : Knob) (v : Spot K none)

/-- Adelic knob at an archimedean place. -/
def ade : Amp (GL2 (Ade K)) := (h.loc v).push v.place.postG

lemma rough_ade : (h.ade v).Rough v.place.postG :=
  (h.rough_loc v).push v.place.continuous_postG

lemma star_loc : star (h.loc v) = h.loc v := by
  rcases v.arch_cases with d|d
  · rw [h.loc_real _ d, ← push_star _ (map_continuous _), h.star_real]
  · rw [h.loc_complex _ d, ← push_star _ (map_continuous _), h.star_complex]

lemma commute_loc (h' : Knob) : Commute (h.loc v) (h'.loc v) := by
  rcases v.arch_cases with d|d
  · rw [h.loc_real _ d, h'.loc_real _ d]
    exact (h.commute_real h').map (pushHom _ (map_continuous (v.realG d).symm))
  · rw [h.loc_complex _ d, h'.loc_complex _ d]
    exact (h.commute_complex h').map (pushHom _ (map_continuous (v.cplxG d).symm))

lemma star_ade : star (h.ade v) = h.ade v := by
  rw [ade, ← push_star _ v.place.continuous_postG, h.star_loc]

lemma commute_ade (h' : Knob) : Commute (h.ade v) (h'.ade v) :=
  (h.commute_loc v h').map (pushHom _ v.place.continuous_postG)

lemma within_power_ade (n : ℕ) (hn : n ≠ 0) :
    (h.ade v).Within {g | ∃ x, x^n = det g} := by
  refine ((h.within_power v n hn).push v.place.postG).mono ?_
  rintro _ ⟨g, ⟨x,hx⟩, rfl⟩
  exact ⟨v.place.postU x, by rw [← map_pow, hx, Place.det_postG]⟩

lemma ade_real (d : v.deg = 1) :
    h.ade v = h.real.push (fun g ↦ v.place.postG ((v.realG d).symm g)) := by
  rw [ade, h.loc_real _ d]
  exact push_push _ (map_continuous _) v.place.continuous_postG

lemma ade_complex (d : v.deg = 2) :
    h.ade v = h.complex.push (fun g ↦ v.place.postG ((v.cplxG d).symm g)) := by
  rw [ade, h.loc_complex _ d]
  exact push_push _ (map_continuous _) v.place.continuous_postG

/-- Transport under a split-place isomorphism. -/
lemma push_ade (w : Spot L none) (f : K →+* L) (e : w.under f = v) (d : v.deg = w.deg) :
    (h.ade v).push (fun g ↦ w.place.postG (Spot.mapG f e (v.place.readG g))) = h.ade w := by
  have c := GL2.continuous_map (Spot.continuous_map f e)
  have cp : Continuous fun g ↦ w.place.postG (Spot.mapG f e (v.place.readG g)) :=
    w.place.continuous_postG.comp (c.comp v.place.continuous_readG)
  rw [ade, push_push _ v.place.continuous_postG cp, ade,
    ← h.push_loc v w (Spot.continuous_map f e) d, push_push _ c w.place.continuous_postG]
  simp only [Place.readG_postG]

end Knob
end OAI.NumberTheory.RankCircuits.LT
