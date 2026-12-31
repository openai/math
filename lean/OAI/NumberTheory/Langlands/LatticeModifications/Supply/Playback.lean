module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fountain

/-!
# Playback of speeds

Use `Tempo.left` and `Tempo.right` to repeat a speed in a bind.
Similarly for decks. They give fountains in two directions:

* Lift a left or a right deck by the obvious projection.
* For a right deck, sample from the vertical fibers by the
  tautological map of the right frame into the bind.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

variable {I J : Type} {U : UFrame I} {V : UFrame J} {X : Type}

section
variable (r : U.Playback V)

def Tick.play (x : Tick U X) : Tick V X :=
  ⟨fun j => x.seq (r.r j), r.up x.lo, r.up x.hi⟩

def Tempo.play (s : Tempo U) : Tempo V :=
  ⟨s.design.play r, s.regime.play r⟩

def Card.play (a : Card U) : Card V :=
  ⟨a.tempo.play r,a.shape,a.name⟩

open Classical in
def Deck.play (D : Deck U) : Deck V := D.image (Card.play r)

lemma Tick.play_mono : Monotone (play (X := X) r) := by
  intro x y h
  rcases h with rfl|h
  · exact le_rfl
  exact Or.inr ⟨r.mono h.1,r.mono h.2.1,r.mono h.2.2⟩

lemma Design.Valid.play {x : Design U} (v : x.Valid) : Valid (x.play r) where
  le := r.mono v.le
  frozen := r.frozen v.frozen
  timing := by
    obtain ⟨e,em,h,k,t⟩ := v.timing
    exact ⟨_,r.mono.comp em,r.mono h, fun i => r.mono (k i),
      fun i => ⟨r.frozen (t i).1,r.preserves (t i).2⟩⟩

lemma Regime.Valid.play {x : Regime U} (v : x.Valid) : Valid (x.play r) where
  le := r.mono v.le
  frozen := r.frozen v.frozen
  fresh := r.preserves v.fresh

lemma Tempo.play_mono : Monotone (play r) :=
  fun _ _ h => ⟨Tick.play_mono r h.1,Tick.play_mono r h.2⟩

lemma Tempo.Step.play {s t : Tempo U} (h : s.Step t) :
    (s.play r).Step (t.play r) :=
  ⟨play_mono r h.1,r.mono h.2⟩

lemma Tempo.Valid.play {s : Tempo U} (v : s.Valid) : (s.play r).Valid :=
  ⟨v.design.play r,v.regime.play r,r.mono v.separated⟩

lemma Tempo.Valid.sync_play {s : Tempo U} (v : s.Valid) : Sync r.r s (s.play r) :=
  ⟨v,v.play r,fun _ => rfl,fun _ => rfl,r.traces _⟩

lemma Card.play_mono : Monotone (play r) :=
  fun _ _ h => ⟨Tempo.play_mono r h.1,h.2⟩

namespace Deck

variable {D : Deck U}

open Classical in
lemma mem_play {b : Card V} : b ∈ D.play r ↔ ∃ a ∈ D, a.play r = b :=
  Finset.mem_image

lemma Valid.play (v : D.Valid) : (D.play r).Valid where
  names := by
    intro x hx y hy h
    obtain ⟨_,ha,rfl⟩ := (mem_play r).mp hx
    obtain ⟨_,hb,rfl⟩ := (mem_play r).mp hy
    exact congrArg _ (v.names ha hb h)
  tempo _ h := by
    obtain ⟨_,ha,rfl⟩ := (mem_play r).mp h
    exact (v.tempo _ ha).play r
  chain _ h _ k := by
    obtain ⟨_,ha,rfl⟩ := (mem_play r).mp h
    obtain ⟨_,hb,rfl⟩ := (mem_play r).mp k
    exact (v.chain _ ha _ hb).imp (fun x => Card.play_mono r x) (fun x => Card.play_mono r x)
  sep _ h _ k := by
    obtain ⟨_,ha,rfl⟩ := (mem_play r).mp h
    obtain ⟨_,hb,rfl⟩ := (mem_play r).mp k
    exact r.mono (v.sep _ ha _ hb)

lemma Valid.sync_play (v : D.Valid) : Sync r.r D (D.play r) := by
  apply Tune.reindex _ r.r.tendsto
  apply tune_of_match v (v.play r)
  · exact fun a ha => ⟨_, (mem_play r).mpr ⟨_,ha,rfl⟩, (v.tempo a ha).sync_play r,rfl,rfl⟩
  · intro b hb
    obtain ⟨_,ha,rfl⟩ := (mem_play r).mp hb
    exact ⟨_, ha, (v.tempo _ ha).sync_play r,rfl,rfl⟩

lemma play_mono {D' : Deck U} (s : D ⊆ D') : D.play r ⊆ D'.play r := by
  intro b hb
  obtain ⟨_,ha,rfl⟩ := (mem_play r).mp hb
  exact (mem_play r).mpr ⟨_,s ha,rfl⟩

open Classical in
lemma play_singleton (a : Card U) : play r {a} = {a.play r} :=
  Finset.image_singleton _ _

open Classical in
lemma play_pair (a b : Card U) : play r {a,b} = {a.play r,b.play r} := by
  simp only [Deck.play,Finset.image_insert,Finset.image_singleton]

end Deck
end

section Left

variable {L : I → Type} (W : ∀ i, UFrame (L i))

abbrev Tempo.left (s : Tempo U) : Tempo (U.bind W) :=
  s.play (U.leftPlayback W)
abbrev Card.left (a : Card U) : Card (U.bind W) :=
  a.play (U.leftPlayback W)
abbrev Deck.left (D : Deck U) : Deck (U.bind W) :=
  D.play (U.leftPlayback W)

lemma Tempo.Valid.sync_left {s : Tempo U} (h : s.Valid) :
    Sync Sigma.fst s (s.left W) := h.sync_play (U.leftPlayback W)

lemma Deck.Valid.sync_left {D : Deck U} (h : D.Valid) :
    Sync Sigma.fst D (D.left W) := h.sync_play (U.leftPlayback W)

end Left

section Right

variable (U)

abbrev Tempo.right (t : Tempo V) : Tempo (U.bindConst V) :=
  t.play (U.rightPlayback V)
abbrev Card.right (a : Card V) : Card (U.bindConst V) :=
  a.play (U.rightPlayback V)
abbrev Deck.right (E : Deck V) : Deck (U.bindConst V) :=
  E.play (U.rightPlayback V)

lemma Tempo.Valid.sample {t : Tempo V} (h : t.Valid) (i : I) :
    Sync (Sigma.mk i) (t.right U) t :=
  ⟨h.play (U.rightPlayback V),h,fun _ => rfl,fun _ => rfl,
    UFrame.Epoch.traces_right U _ i⟩

lemma Deck.Valid.sample {E : Deck V} (v : E.Valid) (i : I) :
    Sync (Sigma.mk i) (E.right U) E := by
  have h := v.sync_play (U.rightPlayback V)
  constructor
  · apply tune_of_match h.right v
    · intro a ha
      obtain ⟨_,hb,rfl⟩ := (mem_play _).mp ha
      exact ⟨_,hb,(v.tempo _ hb).sample U i,rfl,rfl⟩
    · exact fun b hb =>
        ⟨_,(mem_play _).mpr ⟨_,hb,rfl⟩,(v.tempo b hb).sample U i,rfl,rfl⟩
  · exact fun ha ha' hb hb' e e' => (h.cmp hb hb' ha ha' e.symm e'.symm).symm

lemma Tempo.right_mono : Monotone (right U (V := V)) :=
  play_mono _

lemma Tempo.Step.right {s t : Tempo V} (h : s.Step t) :
    (s.right U).Step (t.right U) := h.play _

end Right

lemma Tempo.left_le_right {s : Tempo U} {t : Tempo V}
    (hs : s.Valid) (ht : t.Valid) :
    s.left (fun _ => V) ≤ t.right U := by
  have a := hs.play (U.leftPlayback (fun _ => V))
  have b := ht.play (U.rightPlayback V)
  exact ⟨Tick.before a.design.le b.design.le (UFrame.Epoch.left_le_right _ _),
    Tick.before a.regime.le b.regime.le (UFrame.Epoch.left_le_right _ _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
