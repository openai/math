module

public import OAI.NumberTheory.Langlands.Grid.Cogrid
import OAI.NumberTheory.Langlands.Grid.GridGen
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# A distributive-sublattice criterion for joint score grids

All levels in a common distributive sublattice suffice, by closing
that lattice for the rank metric and adjoining one grid at a time.
-/

namespace OAI.NumberTheory.Langlands.Grid
open Set

variable {L : Type*} [CompleteLattice L]
  {ι : Type*}

private structure FlatSet (s : Set L) : Prop where
  top : ⊤ ∈ s
  bot : ⊥ ∈ s
  sup ⦃x y⦄ : x ∈ s → y ∈ s → x ⊔ y ∈ s
  inf ⦃x y⦄ : x ∈ s → y ∈ s → x ⊓ y ∈ s
  dist ⦃x y z⦄ : x ∈ s → y ∈ s → z ∈ s → x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z

section
variable [Ranked L] [CutOK L]
  [MetricSpace L] [RankMetric L]
  {s : Set L}

omit [CutOK L] in
private lemma FlatSet.closure' (h : FlatSet s) : FlatSet (closure s) := by
  have := RankMetric.topologicalLattice L
  refine ⟨subset_closure h.top, subset_closure h.bot, ?_, ?_, ?_⟩
  · intro x y hx hy
    have hsep : MapsTo (fun p : L × L => p.1 ⊔ p.2) (s ×ˢ s) s :=
      fun _ hp => h.sup hp.1 hp.2
    exact hsep.closure continuous_sup (show (x,y) ∈ closure (s ×ˢ s) by
      rw [closure_prod_eq]; exact ⟨hx, hy⟩)
  · intro x y hx hy
    have hsep : MapsTo (fun p : L × L => p.1 ⊓ p.2) (s ×ˢ s) s :=
      fun _ hp => h.inf hp.1 hp.2
    exact hsep.closure continuous_inf (show (x,y) ∈ closure (s ×ˢ s) by
      rw [closure_prod_eq]; exact ⟨hx, hy⟩)
  · intro x y z hx hy hz
    have he : EqOn (fun p : L × L × L => p.1 ⊓ (p.2.1 ⊔ p.2.2))
        (fun p => p.1 ⊓ p.2.1 ⊔ p.1 ⊓ p.2.2) (s ×ˢ s ×ˢ s) :=
      fun _ hp => h.dist hp.1 hp.2.1 hp.2.2
    exact he.closure (by fun_prop) (by fun_prop) (show (x,y,z) ∈ closure (s ×ˢ s ×ˢ s) by
      rw [closure_prod_eq, closure_prod_eq]; exact ⟨hx,hy,hz⟩)

variable [Finite ι] {F : ι → Score L}

private lemma FlatSet.cut (h : FlatSet s) (hc : IsClosed s)
    (hg : Cogrid F) (hf : ∀ i t, (F i).ge t ∈ s) {u} (hu : UpperEvent u) :
    hg.grid.cut u ∈ s := by
  refine hg.grid.cut_induction (P := (· ∈ s))
    (fun p : ι × ℚ => (hg.realizes p.1).event_ge p.2) ?_ hc h.top h.bot
    (fun _ _ hx => h.sup hx) (fun _ _ hx => h.inf hx) ?_ hu
  · intro x y hxy i
    by_contra! hn
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hn
    exact hq.not_ge (hxy (i,q) hq'.le)
  · intro p
    rw [(hg.realizes p.1).cut_ge p.2]
    exact hf _ _

private lemma FlatSet.compatible (h : FlatSet s) (hc : IsClosed s)
    (hg : Cogrid F) (hf : ∀ i t, (F i).ge t ∈ s) {x} (hx : x ∈ s) :
    hg.grid.Compatible x := by
  intro u v hu hv
  simp only [hg.grid.cut_union hu hv, inf_comm _ x]
  exact h.dist hx (h.cut hc hg hf hu) (h.cut hc hg hf hv)

private lemma FlatSet.cogrid (h : FlatSet s) (hc : IsClosed s)
    (hf : ∀ i t, (F i).ge t ∈ s) : Cogrid F := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ I : Finset ι, Cogrid (fun i : I => F i) from
    (this Finset.univ).comp (fun i : ι => ⟨i, Finset.mem_univ i⟩)
  intro I
  induction I using Finset.induction with
  | empty => exact Cogrid.of_isEmpty
  | @insert i I _ ih =>
    have g : Cogrid (fun _ : Unit => F i) := .of_pair _ (F i) (fun _ => Or.inl rfl)
    have hf' (j : I) (t) := hf j t
    obtain ⟨K,hK⟩ : ∃ K, Joint g.grid ih.grid K := exists_joint
      ⟨fun hu => h.compatible hc g (fun _ => hf i) (h.cut hc ih hf' hu),
       fun hu => h.compatible hc ih hf' (h.cut hc g (fun _ => hf i) hu)⟩
    have hr (j : ↥(insert i I)) : ∃ f, K.Realizes (F j) f := by
      obtain ⟨j,hj⟩ := j
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact ⟨_, (g.realizes ()).fst hK⟩
      · exact ⟨_, (ih.realizes ⟨j,hj'⟩).snd hK⟩
    choose f hf using hr
    exact Cogrid.of_realizes hf

end

variable [Ranked L] [CutOK L] [Finite ι] {F : ι → Score L}

/-- Scores with levels in a distributive sublattice have a common grid. -/
public lemma Cogrid.of_distrib (s : Set L)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ⊔ y ∈ s ∧ x ⊓ y ∈ s)
    (hd : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z)
    (hf : ∀ i t, (F i).ge t ∈ s ∨ (F i).ge t = ⊤) :
    Cogrid F := by
  let := Ranked.metricSpace L
  have h : FlatSet (insert ⊤ (insert ⊥ s)) := by
    refine ⟨by simp, by simp, ?_, ?_, ?_⟩
    · simp only [mem_insert_iff]
      rintro x y (rfl|rfl|hx) (rfl|rfl|hy) <;> simp [*]
    · simp only [mem_insert_iff]
      rintro x y (rfl|rfl|hx) (rfl|rfl|hy) <;> simp [*]
    · simp only [mem_insert_iff]
      rintro x y z (rfl|rfl|hx) <;> try simp
      rintro (rfl|rfl|hy) <;> try simp
      rintro (rfl|rfl|hz) <;> try simp
      exact hd _ hx _ hy _ hz
  apply h.closure'.cogrid isClosed_closure
  intro i t
  apply subset_closure
  rcases hf i t with hm | hm <;> simp [hm]

public lemma Cogrid.of_levels {M : Type*} [DistribLattice M] (φ : M → L)
    (hs : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y)
    (hi : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y)
    (hf : ∀ i t, (F i).ge t ∈ Set.range φ ∨ (F i).ge t = ⊤) :
    Cogrid F := by
  refine Cogrid.of_distrib _ ?_ ?_ hf
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨⟨_, hs x y⟩, ⟨_, hi x y⟩⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _ ⟨z,rfl⟩
    simp only [← hs, ← hi, inf_sup_left]

end OAI.NumberTheory.Langlands.Grid
