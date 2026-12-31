module

public import OAI.NumberTheory.Langlands.Profile.Plateaux

/-! # Local envelopes for profiles -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Profile

open Set Function Filter Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
variable {D : Profile G → Prop}

theorem Pleat.envelope (h : Pleat D) (f : Profile G) {V} (hv : tsupport f ⊆ interior V) :
    ∃ q, D q ∧ support q.toFun ⊆ V ∧ f ≤ q := by
  let P (s : Set (TimeGroup G)) := ∃ q, D q ∧ (∀ x, x ∉ V → q x = 0) ∧ ∀ x ∈ s, f x ≤ q x
  suffices j : P (tsupport f) by
    obtain ⟨q,d,l,H⟩ := j
    refine ⟨q,d,fun x hx => by_contra fun hn => hx (l x hn),fun x => ?_⟩
    rcases eq_or_ne (f x) 0 with e | e
    · exact e.trans_le (q.nonneg_apply x)
    exact H x (subset_tsupport _ e)
  refine f.hasCompactSupport.induction_on (p := P) ⟨0,h.zero,fun _ _ => rfl, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨q,d,l,H⟩
    exact ⟨q,d,l,fun x hx => H x (hst hx)⟩
  · rintro s t ⟨q,d,l,H⟩ ⟨r,d',l',H'⟩
    refine ⟨_,h.sup d d',?_,fun x hx =>
      hx.elim (fun h => (H x h).trans le_sup_left) (fun h => (H' x h).trans le_sup_right)⟩
    intro x hx
    exact show q x ⊔ r x = _ by rw [l x hx,l' x hx,sup_idem]
  intro z hz
  obtain ⟨c,hc⟩ := f.bdd
  obtain ⟨q,d,s,_,e⟩ := h.clip z V (mem_interior_iff_mem_nhds.mp (hv hz)) (max c 1) (by positivity)
  exact ⟨_,mem_nhdsWithin_of_mem_nhds e,q,d,fun x hx => by_contra fun n => hx (s n),
    fun x hx => (((le_abs_self _).trans (hc x)).trans le_sup_left).trans_eq (Eq.symm hx)⟩

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [T2Space G] [SecondCountableTopology G]

theorem Pleat.dense_supported (h : Pleat D) (inf : ∀ ⦃f g⦄, D f → D g → D (f ⊓ g))
    (f : Profile G) {V} (cv : IsClosed V) (hv : tsupport f ⊆ interior V)
    (ε : ℝ) (he : 0 < ε) : ∃ q, D q ∧ tsupport q ⊆ V ∧ dist f q < ε := by
  obtain ⟨r,h'r,sr,le⟩ := h.envelope f hv
  obtain ⟨q,d,eq⟩ := Metric.mem_closure_iff.mp (h.dense f) ε he
  refine ⟨_,inf d h'r,closure_minimal (subset_trans ?_ sr) cv,?_⟩
  · intro x hx ex
    apply hx
    change q x ⊓ r x = 0
    rw [ex, inf_eq_right.mpr (q.nonneg_apply x)]
  · simpa only [inf_eq_left.mpr le] using (dist_inf_le f q r).trans_lt eq

end OAI.NumberTheory.Langlands.Profile
