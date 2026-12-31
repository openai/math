module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Aroma
import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Trident
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Playback

/-!
# Sending a turnstile bound between decks via a third lane

Adapted from Trident.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Anther

open Supply PIT Filter Crest KH
set_option autoImplicit false

variable {I J : Type} {U : UFrame I} {V : UFrame J} {d : Deck U} {e : Deck V}
  {f : Face} {x : Qty} {g : Sigils → ℝ} {a : ℝ} {A : I → Tokens} {m : I → Marker}

private def Ready (f : Face) (d : Deck U) : Prop := d.Under f ∧ d.Covers f

private def Good (d : Deck U) (g : Sigils → ℝ) (a : ℝ) (A : I → Tokens) : Prop :=
  ∀ b : ℝ, a < b → ∀ᶠ i in U.f, g (glyph d A i) < b

private def Buys (d : Deck U) (f : Face) (x : Qty) (g : Sigils → ℝ) (a : ℝ) : Prop :=
  ∀ {A m}, Tier d f 3 x A m → Good d g a A

variable (cash : Turnstile f x g) (ne : f.Nonempty) (w : f.White x)
include cash

private theorem buys_iff (hd : Ready f d) (t : Tier d f 3 x A m) :
    Buys d f x g a ↔ Good d g a A := by
  refine ⟨fun buy => buy t, ?_⟩
  intro h B n tn b ab
  obtain ⟨c,l,r⟩ := exists_between ab
  filter_upwards [h c l, (cash hd.1 hd.2 tn t).eventually
    (gt_mem_nhds (sub_pos.mpr r))] with i hi eq
  linarith

include ne w

private theorem transport (hd : Ready f d) (he : Ready f e)
    (r : V.Reindex U) (inc : ∀ j, d.tray (r j) ⊆ e.tray j) :
    Buys d f x g a ↔ Buys e f x g a := by
  obtain ⟨A,m,t⟩ := gilt_exists hd.1.valid hd.1.nonempty hd.2 ne 3 w
  have t' := t.takes r.tendsto he.1.valid inc
  rw [buys_iff cash hd t.toOrdMark, buys_iff cash he t'.toOrdMark]
  refine forall₂_congr fun b _ => ?_
  rw [← r.eventually_iff]
  refine eventually_congr ?_
  filter_upwards [r.tendsto.eventually t.allowed.valid] with j tj
  have eq : glyph d A (r j) = glyph e (A ∘ r) j :=
    letters_stable (inc j) (he.1.valid.tray_names j) tj
  rw [eq]

private def Right (f : Face) (z : Card U) : Prop :=
  z.tempo.Valid ∧ z.shape = f

omit cash w in
private theorem ready (v : d.Valid) (n : d.Nonempty) (r : ∀ z ∈ d, Right f z) :
    Ready f d :=
  ⟨⟨v,n, fun z h => (r z h).2.symm ▸ ne, fun _ h => (r _ h).2.le⟩, fun _ h => (r _ h).2.ge⟩

omit cash w in
private theorem Right.one {z : Card U} (r : Right f z) : Ready f ({z} : Deck U) :=
  ready ne (Deck.valid_singleton z r.1) (Finset.singleton_nonempty _) (by simpa using r)


private theorem focus (hd : Ready f d) {z : Card U} (hz : Right f z) (mem : z ∈ d) :
    Buys {z} f x g a ↔ Buys d f x g a :=
  transport cash ne w (hz.one ne) hd ⟨id,tendsto_id⟩
    (Deck.tray_mono (Finset.singleton_subset_iff.mpr mem))

private theorem hop {l r : Card U} (hl : Right f l) (hr : Right f r)
    (step : l.tempo.Step r.tempo) (names : l.name ≠ r.name) :
    Buys {l} f x g a ↔ Buys {r} f x g a := by
  classical
  have deck : Ready f ({l,r} : Deck U) :=
    ready ne (Deck.valid_pair hl.1 hr.1 step (hl.2.trans hr.2.symm).le names)
      ⟨l, by simp⟩ (by simpa using And.intro hl hr)
  exact (focus cash ne w deck hl (by simp)).trans (focus cash ne w deck hr (by simp)).symm

private theorem over {l r : Card U} (hl : Right f l) (hr : Right f r)
    (le : l.tempo ≤ r.tempo) :
    Buys {l} f x g a ↔ Buys {r} f x g a := by
  let m : Card U := ⟨⟨l.tempo.design,r.tempo.regime⟩, f, max l.name r.name + 1⟩
  have hm : Right f m := ⟨⟨hl.1.design, hr.1.regime,
    hl.1.separated.trans (Tick.lo_le le.2)⟩, rfl⟩
  refine (hop cash ne w hl hm ⟨⟨le_rfl,le.2⟩,hl.1.separated⟩ ?_).trans
    (hop cash ne w hm hr ⟨⟨le.1,le_rfl⟩,hr.1.separated⟩ ?_)
  all_goals simp only [m]; omega

private theorem playback (hd : Ready f d) (r : U.Playback V) {z : Card U}
    (mem : z ∈ d) :
    Right f (z.play r) ∧ (Buys d f x g a ↔ Buys {z.play r} f x g a) := by
  have h : Right f z := ⟨hd.1.valid.tempo _ mem,
    Finset.Subset.antisymm (hd.1.sub _ mem) (hd.2 _ mem)⟩
  have h' : Right f (z.play r) := ⟨h.1.play r, h.2⟩
  refine ⟨h', (focus cash ne w hd h mem).symm.trans
    (transport cash ne w (h.one ne) (h'.one ne) r.r fun j => ?_)⟩
  rw [Deck.tray, Deck.tray, Finset.image_singleton, Finset.image_singleton]
  exact Finset.Subset.refl _

private theorem flip_iff (hd : Ready f d) (he : Ready f e) :
    Buys d f x g a ↔ Buys e f x g a := by
  obtain ⟨_,ml⟩ := hd.1.nonempty
  obtain ⟨_,mr⟩ := he.1.nonempty
  obtain ⟨hl,l⟩ := playback (a := a) cash ne w hd (U.leftPlayback fun _ => V) ml
  obtain ⟨hr,r⟩ := playback (a := a) cash ne w he (U.rightPlayback V) mr
  rw [l,r]
  exact over cash ne w hl hr (Tempo.left_le_right (hd.1.valid.tempo _ ml) (he.1.valid.tempo _ mr))

omit cash ne w

public theorem flip : Flip := by
  intro I J U V d e f A B m n x fare a b ne cash lt hd cd t he ce t' near
  apply ((flip_iff cash ne t.white ⟨hd,cd⟩ ⟨he,ce⟩).mp _ t') b lt
  exact (buys_iff cash ⟨hd,cd⟩ t).mpr fun _ h => near.mono fun _ l => l.trans h

end OAI.NumberTheory.Langlands.LatticeModifications.Anther
