module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Barge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll

/-! # High markers without changing the scale -/
public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure
open PIT Supply Filter

private def raise (m : Supply.Marker) : Supply.Marker := { m with low := false }

private theorem gain {t : Tokens} {m : Supply.Marker} (sub : m.word ⊆ t)
    (reg : t.Regular) : (raise m).word = m.word := by
  rcases m.slots.eq_empty_or_nonempty with e|⟨k,hk⟩
  · simp [Supply.Marker.word, raise, e]
  · cases m with
    | mk a b c d l =>
      cases l
      · rfl
      · exact (reg _ (sub (Finset.mem_image_of_mem _ hk)) _ rfl).elim

variable {I : Type} {M : Machine I} {s : PIT.Station I} {w : Qty} {a : Batch M.N}

theorem hoist (h : Swarm s w a) (reg : ∀ᶠ i in s.U.f, (a.use i).Regular) :
    ∃ m : Stamping a, Floats s w m ∧ ∀ i j, (m i j).low = false := by
  obtain ⟨m,H⟩ := h.floats
  have k : ∀ᶠ i in s.U.f, ∀ j, (raise (m i j)).word = (m i j).word := by
    filter_upwards [reg,H.valid] with i r v j
    exact gain (fun _ a0 => a.subset_use i j ((v j).1.subset a0)) r
  refine ⟨fun i j => raise (m i j), ⟨h.toShoal,h.white,?_,?_⟩,fun _ _ => rfl⟩
  · filter_upwards [H.valid,k] with i v e j
    obtain ⟨z,p,q⟩ := v j
    exact ⟨⟨by rw [e]; exact z.subset, by rw [e]; exact z.before⟩,p,q⟩
  · obtain ⟨c,z⟩ := H.bound
    refine ⟨c,?_⟩
    filter_upwards [z,k] with i b e
    simpa only [Stamping.mass, Scale.unit, e] using b

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
