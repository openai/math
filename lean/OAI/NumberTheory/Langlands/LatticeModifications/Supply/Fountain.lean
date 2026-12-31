module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Fountains

Deck compatibility over repeats and sampling. A sync is along an index map,
not necessarily respecting the outer filters: in sampling we use a family
of such maps. Precisely the inner ordinary-design tests at each subdeck's
epoch go along this map (`Sync.epoch`).
-/

@[expose] public section

open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

variable {I J K : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}
  {f : J → I} {g : K → J}

structure Tempo.Sync (f : J → I) (s : Tempo U) (t : Tempo V) : Prop where
  left : s.Valid
  right : t.Valid
  design (j) : s.design.seq (f j) = t.design.seq j
  regime (j) : s.regime.seq (f j) = t.regime.seq j
  traces : UFrame.Epoch.Traces f s.regime.lo t.regime.lo

lemma Tempo.Valid.sync_id {s : Tempo U} (h : s.Valid) : Sync id s s :=
  ⟨h,h,fun _ => rfl,fun _ => rfl,.id _⟩

lemma Tempo.Sync.comp {s : Tempo U} {t : Tempo V} {u : Tempo W}
    (h : Sync f s t) (k : Sync g t u) : Sync (f ∘ g) s u :=
  ⟨h.left,k.right,fun _ => (h.design _).trans (k.design _),
    fun _ => (h.regime _).trans (k.regime _),h.traces.comp k.traces⟩

structure Card.Sync (f : J → I) (a : Card U) (b : Card V) : Prop where
  tempo : Tempo.Sync f a.tempo b.tempo
  shape : a.shape = b.shape
  name : a.name = b.name

lemma Card.Sync.ticket {a : Card U} {b : Card V} (h : Sync f a b) (j) :
    a.ticket (f j) = b.ticket j := by
  unfold Card.ticket
  rw [h.tempo.design j,h.tempo.regime j,h.shape,h.name]

lemma Card.Sync.comp {a : Card U} {b : Card V} {c : Card W}
    (h : Sync f a b) (k : Sync g b c) : Sync (f ∘ g) a c :=
  ⟨h.tempo.comp k.tempo,h.shape.trans k.shape,h.name.trans k.name⟩

namespace Deck

def names (D : Deck U) : Finset ℕ := D.image Card.name

def select (D : Deck U) (s : Finset ℕ) : Deck U := D.filter (fun a => a.name ∈ s)

variable {D D' : Deck U} {E E' : Deck V} {F : Deck W}

lemma select_subset (D : Deck U) (s : Finset ℕ) : D.select s ⊆ D :=
  Finset.filter_subset ..

lemma names_select (D : Deck U) (s : Finset ℕ) : (D.select s).names = D.names ∩ s := by
  ext n
  simp only [names, select, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨a,⟨ha,hs⟩,rfl⟩; exact ⟨⟨a,ha,rfl⟩,hs⟩
  · rintro ⟨⟨a,ha,rfl⟩,hs⟩; exact ⟨a,⟨ha,hs⟩,rfl⟩

lemma Valid.select_names (v : D.Valid) (s : D' ⊆ D) : D.select D'.names = D' := by
  ext a
  simp only [Deck.names, select, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨ha,b,hb,e⟩; exact v.names (s hb) ha e ▸ hb
  · exact fun h => ⟨s h,a,h,rfl⟩

/-- Valid, in bijection by names, tracing each card's tempo. -/
structure Tune (f : J → I) (D : Deck U) (E : Deck V) : Prop where
  left : D.Valid
  right : E.Valid
  names : D.names = E.names
  cards {a b} : a ∈ D → b ∈ E → a.name = b.name → Card.Sync f a b

/-- Valid, in order-preserving bijection by names, tracing each card's tempo. -/
structure Sync (f : J → I) (D : Deck U) (E : Deck V) : Prop extends Tune f D E where
  cmp {a a' b b'} : a ∈ D → a' ∈ D → b ∈ E → b' ∈ E →
    a.name = b.name → a'.name = b'.name → (a ≤ a' ↔ b ≤ b')

lemma Tune.find (h : Tune f D E) {a} (ha : a ∈ D) :
    ∃ b ∈ E, Card.Sync f a b := by
  have w : a.name ∈ E.names := h.names ▸ (Finset.mem_image_of_mem _ ha : a.name ∈ D.names)
  obtain ⟨b,hb,e⟩ := Finset.mem_image.mp w
  exact ⟨b,hb,h.cards ha hb e.symm⟩

lemma Tune.find' (h : Tune f D E) {b} (hb : b ∈ E) :
    ∃ a ∈ D, Card.Sync f a b := by
  have w : b.name ∈ D.names := h.names.symm ▸ (Finset.mem_image_of_mem _ hb : b.name ∈ E.names)
  obtain ⟨a,ha,e⟩ := Finset.mem_image.mp w
  exact ⟨a,ha,h.cards ha hb e⟩

lemma Tune.nonempty_iff (h : Tune f D E) : D.Nonempty ↔ E.Nonempty := by
  have : D.names.Nonempty ↔ E.names.Nonempty := by rw [h.names]
  simpa [Deck.names] using this

lemma Tune.tray (h : Tune f D E) (j) : D.tray (f j) = E.tray j := by
  ext t
  simp only [Deck.tray,Finset.mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,hb,w⟩ := h.find ha
    exact ⟨_,hb,(w.ticket j).symm⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨a,ha,w⟩ := h.find' hb
    exact ⟨_,ha,w.ticket j⟩

lemma Tune.covers_iff (h : Tune f D E) (G) : D.Covers G ↔ E.Covers G := by
  constructor
  · intro c b hb
    obtain ⟨a,ha,w⟩ := h.find' hb
    exact w.shape ▸ c _ ha
  · intro c a ha
    obtain ⟨b,hb,w⟩ := h.find ha
    exact w.shape.symm ▸ c _ hb

lemma Tune.sync (h : Tune f D E) (h' : ∀ᶠ j in V.f, D.Focus (f j)) : Sync f D E := by
  obtain ⟨j,fd,fe⟩ := (h'.and h.right.focus).exists
  refine ⟨h,?_⟩
  intro a a' b b' ha ha' hb hb' e e'
  rw [fd.cmp ha ha',fe.cmp hb hb',(h.cards ha hb e).ticket j,(h.cards ha' hb' e').ticket j]

lemma Tune.reindex (h : Tune f D E) (hf : Tendsto f V.f U.f) : Sync f D E :=
  h.sync (hf.eventually h.left.focus)

lemma sync_family {L : J → Type} {V' : ∀ j, UFrame (L j)} (π : (V.bind V').Reindex U)
    {E : ∀ j, Deck (V' j)}
    (h : ∀ᶠ j in V.f, Tune (fun l => π ⟨j,l⟩) D (E j)) :
    ∀ᶠ j in V.f, Sync (fun l => π ⟨j,l⟩) D (E j) := by
  obtain ⟨_,w⟩ := h.exists
  have t := (V.eventually_bind).mp (π.eventually_iff.mpr w.left.focus)
  filter_upwards [h,t] with j hj tj
  exact hj.sync tj

lemma tune_of_match (vd : D.Valid) (ve : E.Valid)
    (h : ∀ a ∈ D, ∃ b ∈ E, Card.Sync f a b)
    (k : ∀ b ∈ E, ∃ a ∈ D, Card.Sync f a b) : Tune f D E where
  left := vd
  right := ve
  names := by
    ext n
    simp only [names,Finset.mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨b,hb,w⟩ := h a ha
      exact ⟨b,hb,w.name.symm⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨a,ha,w⟩ := k b hb
      exact ⟨a,ha,w.name⟩
  cards := by
    intro a b ha hb n
    obtain ⟨b',hb',w⟩ := h a ha
    exact ve.names hb' hb (w.name.symm.trans n) ▸ w

open Classical in
lemma tune_pair {a a' : Card U} {b b' : Card V}
    (vd : Valid ({a,a'} : Deck U)) (ve : Valid ({b,b'} : Deck V))
    (w : Card.Sync f a b) (w' : Card.Sync f a' b') :
    Tune f ({a,a'} : Deck U) ({b,b'} : Deck V) := by
  apply tune_of_match vd ve <;> simp [w,w']

lemma sync_singleton {a : Card U} {b : Card V} (w : Card.Sync f a b) :
    Sync f ({a} : Deck U) ({b} : Deck V) := by
  refine ⟨tune_of_match (valid_singleton a w.tempo.left) (valid_singleton b w.tempo.right)
    (by simpa using w) (by simpa using w), ?_⟩
  simp only [Finset.mem_singleton]
  rintro _ _ _ _ rfl rfl rfl rfl _ _
  exact iff_of_true le_rfl le_rfl

lemma Valid.sync_id (v : D.Valid) : Sync id D D := by
  apply Tune.reindex _ tendsto_id
  refine tune_of_match v v (fun a ha => ⟨a,ha,?_⟩) (fun a ha => ⟨a,ha,?_⟩)
    <;> exact ⟨(v.tempo a ha).sync_id,rfl,rfl⟩

lemma Sync.comp (h : Sync f D E) (k : Sync g E F) : Sync (f ∘ g) D F where
  left := h.left
  right := k.right
  names := h.names.trans k.names
  cards ha hc e := by
    obtain ⟨_,hb,w⟩ := h.find ha
    exact w.comp (k.cards hb hc (w.name.symm.trans e))
  cmp ha ha' hc hc' e e' := by
    obtain ⟨_,hb,w⟩ := h.find ha
    obtain ⟨_,hb',w'⟩ := h.find ha'
    exact (h.cmp ha ha' hb hb' w.name w'.name).trans
      (k.cmp hb hb' hc hc' (w.name.symm.trans e) (w'.name.symm.trans e'))

lemma Sync.sub (h : Sync f D E) (sd : D' ⊆ D) (se : E' ⊆ E) (w : D'.names = E'.names) :
    Sync f D' E' where
  left := h.left.sub sd
  right := h.right.sub se
  names := w
  cards ha hb := h.cards (sd ha) (se hb)
  cmp ha ha' hb hb' := h.cmp (sd ha) (sd ha') (se hb) (se hb')

lemma Sync.select (h : Sync f D E) (s) : Sync f (D.select s) (E.select s) :=
  h.sub (select_subset ..) (select_subset ..) (by rw [names_select,names_select,h.names])

lemma Sync.sub_left (h : Sync f D E) (sd : D' ⊆ D) :
    Sync f D' (E.select D'.names) := by
  simpa only [h.left.select_names sd] using h.select D'.names

lemma Sync.sub_right (h : Sync f D E) (se : E' ⊆ E) :
    Sync f (D.select E'.names) E' := by
  simpa only [h.right.select_names se] using h.select E'.names

lemma Sync.first (h : Sync f D E) (n : D.Nonempty) : Card.Sync f D.first E.first := by
  obtain ⟨⟨ha,ma⟩,ka⟩ := h.left.first_spec n
  obtain ⟨⟨hb,mb⟩,kb⟩ := h.right.first_spec (h.nonempty_iff.mp n)
  obtain ⟨x,hx,wx⟩ := h.find' hb
  obtain ⟨y,hy,wy⟩ := h.find ha
  have e := h.cmp ha hx hy hb wy.name wx.name
  have e' := h.cmp hx ha hb hy wx.name wy.name
  refine h.cards ha hb (le_antisymm ?_ ?_)
  · rw [← wx.name]
    exact ka x ⟨hx,fun a h => (e'.mpr (mb _ hy)).trans (ma a h)⟩
  · rw [wy.name]
    exact kb y ⟨hy,fun b h => (e.mp (ma _ hx)).trans (mb b h)⟩

lemma Sync.last (h : Sync f D E) (n : D.Nonempty) : Card.Sync f D.last E.last := by
  obtain ⟨⟨ha,ma⟩,ka⟩ := h.left.last_spec n
  obtain ⟨⟨hb,mb⟩,kb⟩ := h.right.last_spec (h.nonempty_iff.mp n)
  obtain ⟨x,hx,wx⟩ := h.find' hb
  obtain ⟨y,hy,wy⟩ := h.find ha
  have e := h.cmp ha hx hy hb wy.name wx.name
  have e' := h.cmp hx ha hb hy wx.name wy.name
  refine h.cards ha hb (le_antisymm ?_ ?_)
  · rw [← wx.name]
    exact ka x ⟨hx,fun a h => (ma a h).trans (e.mpr (mb _ hy))⟩
  · rw [wy.name]
    exact kb y ⟨hy,fun b h => (mb b h).trans (e'.mp (ma _ hx))⟩

lemma Sync.epoch (h : Sync f D E) (n : D.Nonempty) :
    UFrame.Epoch.Traces f D.epoch E.epoch :=
  (h.first n).tempo.traces

end Deck
end OAI.NumberTheory.Langlands.LatticeModifications.Supply
