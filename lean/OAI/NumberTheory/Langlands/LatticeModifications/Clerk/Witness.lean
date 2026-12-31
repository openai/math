module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Swap
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Pinned.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation

/-! Booking clients. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter PIT Supply Custodian
open scoped Topology Ac

variable {I : Type} {M : Machine I} {p : Lamps M}
variable {r : PIT.Station I} {x : Qty} {m : I → Marker} {c : ℝ}

lemma rent (M : Machine I) (r : PIT.Station I) (m) (hc : 0 ≤ c) :
    ∃ E : Battery M, ∀ i, (M.bench i).rank (E i) * r.unit m i = c := by
  have q (i) : 0 < r.unit m i := (r.s i).unit_pos _
  choose E h using fun i => (M.bench i).has_rank _ (div_nonneg hc (q i).le)
  exact ⟨E, fun i => by rw [h i,div_mul_cancel₀ _ (q i).ne']⟩

lemma Pinned.booking (M : Machine I) (h : Pinned r m)
    (w : r.Adjusted) (hx : r.F.White x) (hc : 0 ≤ c) :
    ∃ a : Client M, Speaking r x a m c ∧ Precise r x a := by
  obtain ⟨A,_,q,b⟩ := h.fixed hx w.pad w.trim (w.refills _ hx.supports hx.nonneg)
  obtain ⟨E,n⟩ := rent M r m hc
  exact ⟨⟨A,E⟩,⟨q,tendsto_const_nhds.congr (fun i => (n i).symm)⟩,
    (Approaches.const hx.supports).congr (b.mono fun _ h => h.symm)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
