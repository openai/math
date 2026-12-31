module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate

/-!
# Uniform box for marks
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace PIT

open Supply Filter

variable {I : Type}

lemma Station.words (s : Station I) (x : Qty) :
    ∃ R, ∀ A m, Mark s x A m →
       ∀ᶠ i in s.U.f, TestWord s.F (s.K i) R (A i) (m i) := by
  let F := insert (0 : ℚ) (s.F.image fun j => x j + s.pad + 1)
  let r := F.max' (Finset.insert_nonempty ..)
  use ↑(max 0 r)
  intro A m h
  have hbd : ∀ᶠ i in s.U.f, ∀ c ∈ s.F, (A i).width c ≤ r :=
    (eventually_all_finset _).mpr fun c hc =>
      (h.width.upper c 1 one_pos).mono fun _ he =>
        he.trans (Finset.le_max' F _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc)))
  filter_upwards [hbd,h.width.current,h.width.le,h.marked,h.allowed.valid,h.allowed.fits]
    with i hb hs hl hm hv hf
  refine ⟨⟨hv,hf,hs,h.white.nonneg.trans hl,fun c => Rat.cast_le.mpr ?_⟩,hm.1,hm.2⟩
  by_cases hc : c ∈ s.F
  · exact (hb c hc).trans (le_max_right ..)
  · exact (hs c hc).le.trans (le_max_left ..)

end PIT
end OAI.NumberTheory.Langlands.LatticeModifications
