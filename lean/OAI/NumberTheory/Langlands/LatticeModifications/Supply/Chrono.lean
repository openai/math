module

public import OAI.NumberTheory.Langlands.UFrame.EpochBind
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck

/-!
# Reading deck order

Basic timing consequences of validity. The weak order of cards
(including ties) is eventually visible in their tickets. The ordinary
epoch is a valid microscopic epoch for all lanes at once.
-/

@[expose] public section

open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

variable {I : Type} {U : UFrame I}

lemma Tick.lo_le {X : Type} {x y : Tick U X} (h : x ≤ y) :
    x.lo ≤ y.lo :=
  h.elim (fun e => le_of_eq (congrArg _ e)) (·.2.1)

lemma Tick.hi_le {X : Type} {x y : Tick U X} (h : x ≤ y) :
    x.hi ≤ y.hi :=
  h.elim (fun e => le_of_eq (congrArg _ e)) (·.2.2)

lemma Tick.before {X : Type} {x y : Tick U X} (hx : x.lo ≤ x.hi)
    (hy : y.lo ≤ y.hi) (h : x.hi ≤ y.lo) : x ≤ y :=
  Or.inr ⟨h, hx.trans h, h.trans hy⟩

lemma Design.Valid.fresh {d : Design U} (v : d.Valid) :
    ∀ᶠ i in U.f, Tendsto (fun j => (d.seq j).n) (d.lo.inn i).f atTop := by
  obtain ⟨_, _, h, _, t⟩ := v.timing
  exact UFrame.Epoch.weaken h (t 0).2

lemma Design.Valid.tendsto {d : Design U} (v : d.Valid) :
    Tendsto (fun i => (d.seq i).n) U.f atTop :=
  d.lo.tendsto v.fresh

lemma Tempo.Valid.ci {s : Tempo U} (v : s.Valid) : U.CI := ⟨_,v.design.tendsto⟩

lemma fresh_above {E : U.Epoch} {x y : I → ℕ} (hx : E.Frozen x)
    (hy : ∀ᶠ i in U.f, Tendsto y (E.inn i).f atTop) :
    ∀ᶠ i in U.f, x i < y i := by
  apply E.eventually_iff.mpr
  filter_upwards [hx,hy] with i hx hy
  filter_upwards [hx,hy.eventually (eventually_gt_atTop (x i))] with j hj hj'
  exact hj.symm ▸ hj'

lemma Design.Valid.cmp {x y : Design U} (hx : x.Valid) (hy : y.Valid) (h : x ≤ y) :
    ∀ᶠ i in U.f, x = y ∨ (x.seq i).n < (y.seq i).n := by
  rcases h with e|h
  · exact Eventually.of_forall fun _ => Or.inl e
  exact (fresh_above ((hx.frozen.comp _).mono h.1) hy.fresh).mono fun _ => Or.inr

lemma Regime.Valid.cmp {x y : Regime U} (hx : x.Valid) (hy : y.Valid) (h : x ≤ y) :
    ∀ᶠ i in U.f, x = y ∨ x.seq i < y.seq i := by
  rcases h with e|h
  · exact Eventually.of_forall fun _ => Or.inl e
  exact (fresh_above (hx.frozen.mono h.1) hy.fresh).mono fun _ => Or.inr

lemma Regime.Valid.antisymm {x y : Regime U} (hx : x.Valid) (hy : y.Valid)
    (h : x ≤ y) (k : y ≤ x) : x = y := by
  obtain ⟨_,e,d⟩ := ((hx.cmp hy h).and (hy.cmp hx k)).exists
  exact e.elim id (fun a => d.elim Eq.symm (fun b => (not_lt_of_gt a b).elim))

lemma Tempo.Valid.antisymm {s t : Tempo U} (hs : s.Valid) (ht : t.Valid)
    (h : s ≤ t) (k : t ≤ s) : s = t := by
  have er := hs.regime.antisymm ht.regime h.2 k.2
  have ed : s.design = t.design := by
    obtain ⟨_,e,d⟩ := ((hs.design.cmp ht.design h.1).and (ht.design.cmp hs.design k.1)).exists
    exact e.elim id (fun a => d.elim Eq.symm (fun b => (not_lt_of_gt a b).elim))
  exact congr (congrArg Tempo.mk ed) er

namespace Deck

variable {D D' : Deck U}

lemma Valid.sub (v : D.Valid) (h : D' ⊆ D) : D'.Valid where
  names := v.names.mono h
  tempo _ a := v.tempo _ (h a)
  chain _ a _ b := v.chain _ (h a) _ (h b)
  sep _ a _ b := v.sep _ (h a) _ (h b)

lemma valid_singleton (a : Card U) (h : a.tempo.Valid) :
    Valid ({a} : Deck U) := by
  constructor
  · rw [Finset.coe_singleton]; exact Set.injOn_singleton ..
  · simpa only [Finset.mem_singleton, forall_eq] using h
  · simp
  · simpa only [Finset.mem_singleton, forall_eq] using h.separated

open Classical in
lemma valid_pair {a b : Card U} (ha : a.tempo.Valid) (hb : b.tempo.Valid)
    (h : a.tempo.Step b.tempo) (sh : a.shape ⊆ b.shape) (n : a.name ≠ b.name) :
    Valid ({a,b} : Deck U) := by
  constructor
  · intro x hx y hy e
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rfl
    · exact (n e).elim
    · exact (n e.symm).elim
    · rfl
  · simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] using And.intro ha hb
  · have k : a ≤ b := ⟨h.1,sh⟩
    simp [k]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨ha.separated, ha.separated.trans (Tick.lo_le h.1.2)⟩, h.2,hb.separated⟩

private lemma select_min {α : Type} [Preorder α] (g : α → ℕ) (S : Finset α) (n : S.Nonempty)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a) :
    let First a := a ∈ S ∧ ∀ b ∈ S, a ≤ b
    ∃ a, First a ∧ ∀ b, First b → g a ≤ g b := by
  intro First
  classical
  have n' : (S.filter First).Nonempty := by
    obtain ⟨a,ha,min⟩ := Set.Finite.exists_minimalFor id _ S.finite_toSet n
    refine ⟨a, Finset.mem_filter.mpr ⟨ha,ha,fun b hb => ?_⟩⟩
    exact (h a ha b hb).elim id (min hb)
  obtain ⟨a,ha,m⟩ := Finset.exists_min_image _ g n'
  exact ⟨a,(Finset.mem_filter.mp ha).2,fun b hb => m _ (Finset.mem_filter.mpr ⟨hb.1,hb⟩)⟩

lemma Valid.first_spec (v : D.Valid) (n : D.Nonempty) :
    D.First D.first ∧ ∀ b, D.First b → D.first.name ≤ b.name :=
  Classical.epsilon_spec (select_min Card.name D n v.chain)

lemma Valid.last_spec (v : D.Valid) (n : D.Nonempty) :
    D.Last D.last ∧ ∀ b, D.Last b → D.last.name ≤ b.name :=
  Classical.epsilon_spec (select_min (α := OrderDual (Card U)) Card.name D n
    (fun _ a _ b => v.chain _ b _ a))

lemma Valid.first_mem (v : D.Valid) (n : D.Nonempty) : D.first ∈ D :=
  (v.first_spec n).1.1

lemma Valid.last_mem (v : D.Valid) (n : D.Nonempty) : D.last ∈ D :=
  (v.last_spec n).1.1

lemma Valid.first_le (v : D.Valid) {a} (ha : a ∈ D) : D.first ≤ a :=
  (v.first_spec ⟨a,ha⟩).1.2 _ ha

lemma Valid.le_last (v : D.Valid) {a} (ha : a ∈ D) : a ≤ D.last :=
  (v.last_spec ⟨a,ha⟩).1.2 _ ha

lemma Valid.design_le (v : D.Valid) {a} (ha : a ∈ D) :
    a.tempo.design.hi ≤ D.epoch :=
  v.sep _ ha _ (v.first_mem ⟨a,ha⟩)

lemma Valid.epoch_le (v : D.Valid) {a} (ha : a ∈ D) :
    D.epoch ≤ a.tempo.regime.lo :=
  Tick.lo_le (v.first_le ha).1.2

lemma Valid.epoch_mono (v : D.Valid) (s : D' ⊆ D) (n : D'.Nonempty) :
    D.epoch ≤ D'.epoch :=
  v.epoch_le (s ((v.sub s).first_mem n))

lemma Valid.design_frozen (v : D.Valid) {a} (ha : a ∈ D) :
    D.epoch.Frozen a.tempo.design.seq :=
  (v.tempo _ ha).design.frozen.mono (v.design_le ha)

lemma Valid.tray_frozen (v : D.Valid) :
    D.epoch.Frozen (fun i => (D.tray i).eraseZoom) := by
  have h : ∀ᶠ i in U.f, ∀ a ∈ D, ∀ᶠ j in (D.epoch.inn i).f,
      a.tempo.design.seq j = a.tempo.design.seq i :=
    (eventually_all_finset D).mpr (fun _ ha => v.design_frozen ha)
  filter_upwards [h] with i hi
  filter_upwards [(eventually_all_finset D).mpr hi] with j hj
  simp only [Tray.eraseZoom,tray,Finset.image_image]
  apply Finset.image_congr
  intro a ha
  simp only [Function.comp_apply, Ticket.eraseZoom, Card.ticket, hj a ha]

lemma Valid.zoom_fresh (v : D.Valid) {a} (ha : a ∈ D) :
    ∀ᶠ i in U.f, Tendsto a.tempo.regime.seq (D.epoch.inn i).f atTop :=
  UFrame.Epoch.weaken (v.epoch_le ha) (v.tempo _ ha).regime.fresh

end Deck

instance : LE Ticket where
  le a b := a.draft.n ≤ b.draft.n ∧ a.zoom ≤ b.zoom ∧ a.shape ⊆ b.shape

instance : Preorder Ticket where
  le_refl _ := ⟨le_rfl,le_rfl,Finset.Subset.refl _⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,h.2.1.trans k.2.1,h.2.2.trans k.2.2⟩

namespace Deck

/-- The weak order of times and shapes can be read on tickets. -/
structure Focus (D : Deck U) (i : I) : Prop where
  cmp {a b} : a ∈ D → b ∈ D → (a ≤ b ↔ a.ticket i ≤ b.ticket i)
  design {a b} : a ∈ D → b ∈ D → (a.ticket i).draft.n = (b.ticket i).draft.n →
    a.tempo.design = b.tempo.design
  regime {a b} : a ∈ D → b ∈ D → (a.ticket i).zoom = (b.ticket i).zoom →
    a.tempo.regime = b.tempo.regime

lemma Valid.focus {D : Deck U} (v : D.Valid) : ∀ᶠ i in U.f, D.Focus i := by
  have e : ∀ᶠ i in U.f, ∀ a ∈ D, ∀ b ∈ D, a ≤ b →
      (a.tempo.design = b.tempo.design ∨ (a.ticket i).draft.n < (b.ticket i).draft.n) ∧
      (a.tempo.regime = b.tempo.regime ∨ (a.ticket i).zoom < (b.ticket i).zoom) := by
    refine (eventually_all_finset D).mpr fun a ha =>
      (eventually_all_finset D).mpr fun b hb => ?_
    by_cases h : a ≤ b
    · exact (((v.tempo _ ha).design.cmp (v.tempo _ hb).design h.1.1).and
        ((v.tempo _ ha).regime.cmp (v.tempo _ hb).regime h.1.2)).mono fun _ w _ => w
    · exact Eventually.of_forall fun _ k => False.elim (h k)
  filter_upwards [e] with i m
  constructor
  · intro a b ha hb
    constructor
    · intro h
      obtain ⟨d,r⟩ := m _ ha _ hb h
      exact ⟨d.elim (fun e => by simp [Card.ticket,e]) le_of_lt,
        r.elim (fun e => by simp [Card.ticket,e]) le_of_lt, h.2⟩
    · intro h
      rcases v.chain _ ha _ hb with k|k
      · exact k
      · obtain ⟨d,r⟩ := m _ hb _ ha k
        exact ⟨⟨(d.resolve_right (not_lt_of_ge h.1)).ge,
          (r.resolve_right (not_lt_of_ge h.2.1)).ge⟩, h.2.2⟩
  · intro a b ha hb h
    rcases v.chain _ ha _ hb with k|k
    · exact (m _ ha _ hb k).1.resolve_right (not_lt_of_ge h.ge)
    · exact ((m _ hb _ ha k).1.resolve_right (not_lt_of_ge h.le)).symm
  · intro a b ha hb h
    rcases v.chain _ ha _ hb with k|k
    · exact (m _ ha _ hb k).2.resolve_right (not_lt_of_ge h.ge)
    · exact ((m _ hb _ ha k).2.resolve_right (not_lt_of_ge h.le)).symm

end Deck
end OAI.NumberTheory.Langlands.LatticeModifications.Supply
