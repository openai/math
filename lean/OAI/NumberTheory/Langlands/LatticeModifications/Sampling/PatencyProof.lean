module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Seawater
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Firm.Gravity
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RootDrop

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall

variable {R : Roster} {D : Setting R}

private lemma brine_local (ω : Brackish.Brine D) {K : Set D.Stone} (h : IsClopen K)
    (live : ∀ x ∈ K, ∃ t, IsClopen t ∧ x ∈ t ∧ ω.val t ≠ ⊤) : ω.val K ≠ ⊤ := by
  have sub {s t : Set D.Stone} (a : IsClopen s) (b : IsClopen t) : IsClopen (s \ t) := a.inter b.compl
  have mono {s t} (a : IsClopen s) (b : IsClopen t) (h : s ⊆ t)
      (f : ω.val t ≠ ⊤) : ω.val s ≠ ⊤ := by
    rw [← Set.union_sdiff_cancel h, ω.union a (sub b a) Set.disjoint_sdiff_right,
      ENNReal.add_ne_top] at f
    exact f.1
  suffices ∃ t, IsClopen t ∧ K ⊆ t ∧ ω.val t ≠ ⊤ from
    let ⟨_,b,i,f⟩ := this; mono h b i f
  refine h.isClosed.isCompact.induction_on (p := fun s => ∃ t, IsClopen t ∧ s ⊆ t ∧ ω.val t ≠ ⊤)
    ⟨∅, isClopen_empty, le_rfl, by rw [ω.empty]; simp⟩ ?_ ?_ ?_
  · rintro s t le ⟨u,a,i,f⟩
    exact ⟨u,a,le.trans i,f⟩
  · rintro s t ⟨u,a,i,f⟩ ⟨v,b,j,g⟩
    refine ⟨_,a.union b,Set.union_subset_union i j,?_⟩
    rw [← Set.union_sdiff_self, ω.union a (sub b a) Set.disjoint_sdiff_right, ENNReal.add_ne_top]
    exact ⟨f, mono (sub b a) b Set.sdiff_subset g⟩
  · intro x m
    obtain ⟨t,b,i,f⟩ := live x m
    exact ⟨t, mem_nhdsWithin_of_mem_nhds (b.isOpen.mem_nhds i), t,b, le_rfl, f⟩

variable {S : Shape R} {O : Layer S} [NeZero O.level] {r : Reading D O}
    {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel}
    {d : ℕ} {H : Hasse s d}

public theorem patencyProof [ChartDimAPI R.k] [AccessAPI R]
    (v : Y.Firm d) (sel : Y.Selects s)
    (h : H.Proper (S.overhead O.level)) (w : H.Welcoming) (rings : Rings r H.line) :
    Patency r H := by
  intro ω m x hx
  refine brine_local ω (x.event_clopen r) fun a e => ?_
  obtain ⟨y,p,u⟩ := root_drop h w v.layer v.sp sel.proper (v.HasDim_sel sel) rings hx e
  exact ⟨_,y.event_clopen r,u,m y p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
