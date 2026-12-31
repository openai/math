module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Upstairs
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.DeckStock
import OAI.NumberTheory.Langlands.LatticeModifications.EntryAdjust
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore

/-!
# Enlarging a tier while retaining a marker
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rasp
open Supply PIT KH Filter

variable {I : Type} {U : UFrame I} {g : Face} {d : Deck U}

theorem extend {x y A b n} (v : d.Valid) (c : d.Covers g) (e : d.Nonempty)
    (h : Tier d g b x A n) (s : g.supports y) (le : x ≤ y) :
    ∃ W, Tier d g b y W n ∧ ∀ᶠ i in U.f, A i ⊆ W i := by
  have fills : (hall d g b).Refills :=
    Station.refills_steps (v.wellStocked c e) (.of_forall fun _ _ => id) (fun _ => id)
  have diff : g.supports (y-x) := s.sub h.white.supports
  obtain ⟨Y,sp,k,r⟩ := fills (y-x) diff (sub_nonneg.mpr le) A h.trim
  have fit : Fits (hall d g b) A n Y := by
    refine ⟨r.mono fun _ => And.left,?_⟩
    filter_upwards [r,h.marked,h.allowed.valid,h.gate] with i r m hv gate
    exact r.2 _ m.2 (m.1.subset.trans hv) gate
  rw [← add_sub_cancel x y]
  exact ⟨_,h.step fit k diff (Buffered.union h.trim sp),
    .of_forall fun _ => Finset.subset_union_left⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rasp
