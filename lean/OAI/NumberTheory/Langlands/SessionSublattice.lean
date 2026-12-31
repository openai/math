module

public import OAI.NumberTheory.Langlands.Panel.Session.SessionBoard
public import OAI.NumberTheory.Langlands.RankSubScore
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.ScoreCAT

/-! The split score cone. -/

public section

namespace OAI.NumberTheory.Langlands

namespace IsRankSub
variable {L : Type*} [CompleteLattice L] [Ranked L] {s : Set L}

theorem byClosure (bot : ⊥ ∈ s) (top : ⊤ ∈ s)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ⊔ y ∈ s) (hi : ∀ x ∈ s, ∀ y ∈ s, x ⊓ y ∈ s) :
    letI := Ranked.metricSpace L; IsRankSub (closure s) := by
  let := Ranked.metricSpace L
  let := RankMetric.topologicalLattice L
  have aux (f : L × L → L) (hf : Continuous f)
      (h : ∀ x ∈ s, ∀ y ∈ s, f (x,y) ∈ s) :
      Set.MapsTo f (closure s ×ˢ closure s) (closure s) := by
    rw [← closure_prod_eq]
    exact Set.MapsTo.closure (fun _ hx => h _ hx.1 _ hx.2) hf
  exact ⟨subset_closure bot, subset_closure top,
    fun x y hx hy => aux _ continuous_sup hs (x := (x,y)) ⟨hx,hy⟩,
    fun x y hx hy => aux _ continuous_inf hi (x := (x,y)) ⟨hx,hy⟩, isClosed_closure⟩

variable [CutOK L]

theorem cone_over (h : IsRankSub s) :
    IsGeoCone {x : Score2 L | x.Over s} where
  zero_mem := h.over_zero
  add_mem x y hx hy := by
    rw [Score2.coneAdd_eq]; exact Score.Over.add h hx hy
  dilate_mem a x hx := by
    rw [Score2.dilate_eq]; exact Score.Over.scale h hx _

theorem closed_over (h : IsRankSub s) :
    IsClosed {x : Score2 L | x.Over s} :=
  letI := Ranked.metricSpace L
  Score2.isClosed_forall_ge_mem h.closed

end IsRankSub

namespace Panel.Session.Clean

variable {τ : Type} {U : UFrame τ} {Ω ι : τ → Type}
  {S : Session U Ω} {L : S.Layouts ι}

theorem rankSub (h : S.Clean L) : IsRankSub (S.splitCuts L) := by
  refine IsRankSub.byClosure (s := {z | ∃ a, S.steady L a ∧ S.packed L a = z})
    ⟨⊥,fun i => Split.stable_bot _,h.packed_bot⟩
    ⟨⊤,fun i => Split.stable_top _,h.packed_top⟩ ?_ ?_
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨_,fun i => (ha i).sup (hb i), h.packed_sup a b⟩
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨_,fun i => (ha i).inf (hb i), h.packed_inf a b⟩

theorem cone (h : S.Clean L) : IsGeoCone {x | S.SplitScore L x} := h.rankSub.cone_over
theorem closed (h : S.Clean L) : IsClosed {x | S.SplitScore L x} := h.rankSub.closed_over

variable [∀ i, Finite (ι i)]
  [API] [BookAPI] [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

theorem split (h : S.Clean L) {x} (hx : S.Calm x) :
    S.SplitScore L (S.eval L x) := by
  intro t
  rw [(h.edges hx).ge_eq]
  exact h.rankSub.iInf_mem fun _ => h.rankSub.iInf_mem fun _ =>
    steady.mem fun i => (S.P i).mixedCut_stable _ _ _

end Panel.Session.Clean
end OAI.NumberTheory.Langlands
