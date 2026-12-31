module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Calibration
import all OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Calibration
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Place
import OAI.NumberTheory.Langlands.LatticeModifications.EntryAdjust
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TuneCell

/-!
# Spotlight supply from Era Age

This closes the width condition in lens calibration:
we need only the Leg Rate, not the homogeneity of rates
on arbitrary markers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide Stereo
open scoped Ac

variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {σ : Theme I} {τ : Theme J}
variable {x : Years K σ} {y : Years K τ}
variable {U : UFrame I} {V : UFrame J}
variable {F : Face} {t : Twin} {p : x.Buttons} {s : ℕ → ℕ} {m : σ.Records}
variable {S T : Finset ℕ}

open Filter

theorem decks_retune {d : Deck U} (h : m.decks d F) (ne : F.Nonempty) :
    (m.station U F).Retune where
  tuned := by
    apply (h.kit.and (h.valid.tuned h.covers)).mono
    rintro i ⟨e,w⟩
    change (m.roster.kit i).Tuned F
    exact e.symm ▸ w
  inflating := h.wellStocked.inflating
  nonempty := ne
  trim := Station.byAddress_spare _ rfl

theorem spotlight_of_decks {d : Deck U} (h : m.decks d F) (ne : F.Nonempty)
    {q} (w : F.White q) :
    Spotlight U F m q := by
  have pin : Placeable (m.station U F) (m.mark F) := by
    refine .of_final h.finalMarker ?_
    exact (tendsto_atTop.1 h.growing 5).mono fun _ e _ => e
  obtain ⟨A,lit,-,-⟩ :=
    pin.place (Theme.Records.adjusted h) w Buffered.empty (.of_forall fun _ => Kit.empty_before _ _)
  obtain ⟨B,focal,-⟩ :=
    Stereo.ammo (decks_retune h ne) rfl lit.toOrdMark.toMark (.of_forall fun _ => rfl)
  exact ⟨B,focal⟩

theorem spotlight (h : Tide.Primed U p s F m) {q} (w : F.White q) :
    Spotlight U F m q := by
  obtain ⟨_,age⟩ := h.age
  exact spotlight_of_decks age.decks age.nonempty w

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
