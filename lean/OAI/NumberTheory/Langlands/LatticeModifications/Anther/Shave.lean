module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Upstairs
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Listed

/-!
# Giving a Tier audition with pure card shapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Anther.Shave

open Supply Filter

variable {I : Type} {U : UFrame I}

open PIT KH

variable {d : Deck U} {f : Face}

def cut (f : Face) (c : Card U) : Card U := {c with shape := f}

open Classical in
def deck (d : Deck U) (f : Face) : Deck U := d.image (cut f)

lemma mem {c : Card U} : c ∈ deck d f ↔ ∃ a ∈ d, cut f a = c := by
  classical exact Finset.mem_image

lemma valid (v : d.Valid) : (deck d f).Valid := by
  constructor
  · intro _ h _ h'
    obtain ⟨a, ha, rfl⟩ := mem.mp h
    obtain ⟨b, hb, rfl⟩ := mem.mp h'
    exact fun e => congrArg _ (v.names ha hb e)
  · intro _ h
    obtain ⟨a, ha, rfl⟩ := mem.mp h
    exact v.tempo a ha
  · intro _ h _ h'
    obtain ⟨a, ha, rfl⟩ := mem.mp h
    obtain ⟨b, hb, rfl⟩ := mem.mp h'
    exact (v.chain _ ha _ hb).imp (fun h => ⟨h.1, le_rfl⟩) (fun h => ⟨h.1, le_rfl⟩)
  · intro _ h _ h'
    obtain ⟨a, ha, rfl⟩ := mem.mp h
    obtain ⟨b, hb, rfl⟩ := mem.mp h'
    exact v.sep _ ha b hb

lemma eq_shape {c : Card U} (h : c ∈ deck d f) : c.shape = f := by
  obtain ⟨a, ha, rfl⟩ := mem.mp h
  rfl

lemma under (v : d.Valid) (ne : d.Nonempty) (hf : f.Nonempty) :
    (deck d f).Under f := by
  classical
  exact ⟨valid v, ne.image _, fun _ h => (eq_shape h).symm ▸ hf,
    fun _ h => (eq_shape h).le⟩

lemma covers : (deck d f).Covers f := fun _ h => (eq_shape h).ge

private lemma blank (e : Deck U) (l : ℕ) (h : ∀ a ∈ e, a.name ≠ l) (i) :
    (e.tray i).lookup l = Classical.epsilon (fun _ => False) := by
  unfold Tray.lookup
  apply congrArg
  funext t
  apply propext
  refine iff_false_intro ?_
  rintro ⟨ht, eq⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
  exact h a ha eq

private lemma agrees (v : d.Valid) (i) (l : ℕ) :
    (((deck d f).tray i).lookup l).draft = ((d.tray i).lookup l).draft ∧
    (((deck d f).tray i).lookup l).zoom = ((d.tray i).lookup l).zoom := by
  by_cases h : ∃ a ∈ d, a.name = l
  · obtain ⟨a, ha, rfl⟩ := h
    have m := mem.mpr ⟨a, ha, show cut f a = _ from rfl⟩
    rw [v.lookup i ha, show a.name = (cut f a).name from rfl, (valid v).lookup i m]
    exact ⟨rfl, rfl⟩
  · push Not at h
    rw [blank d l h, blank (deck d f) l]
    · exact ⟨rfl, rfl⟩
    intro _ h'
    obtain ⟨a, ha, rfl⟩ := mem.mp h'
    exact h a ha

lemma zoom (v : d.Valid) (i) :
    ((deck d f).tray i).zoom = (d.tray i).zoom := funext fun l => (agrees v i l).2

lemma hear (v : d.Valid) (i) (A : Tokens) :
    letters ((deck d f).tray i) A = letters (d.tray i) A := by
  have hz : ((deck d f).tray i).badgeZoom = (d.tray i).badgeZoom := by
    unfold Tray.badgeZoom
    rw [zoom v]
  simp only [letters, Tray.base, (agrees (f := f) v i _).1, hz]

lemma score (v : d.Valid) (i) (t : Token) :
    ((deck d f).kit i).score t = (d.kit i).score t := by
  simp only [Kit.score, Deck.kit, Tray.kit, zoom v]

lemma paid {A : Tokens} (h : A.Plain) (sup : f.supports A.width)
    {t : Token} (ht : t ∈ A) {k : ℕ} (step : t.kind = .step k) :
    (t.slot, k) ∈ f := by
  by_contra hh
  have z : A.width (t.slot, k) = 0 := sup _ hh
  have le : t.width ≤ A.width := fun _ => Finset.single_le_sum
    (fun s hs => Token.width_nonneg (h s hs) _) ht
  have l := le (t.slot, k)
  rw [z, Token.width_of_step step, ite_eq_left rfl] at l
  exact (mesh_pos _).not_ge l

private lemma listed {i : I} {A : Tokens} (h : A.Plain) (sup : f.supports A.width)
    (fits : A.Fits f) (ok : A ⊆ (d.kit i).tokens) :
    A ⊆ ((deck d f).kit i).tokens := by
  intro t ht
  obtain ⟨_, tk, l⟩ := Tray.tokens_iff.mp (ok ht)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp tk
  have m : cut f a ∈ deck d f := mem.mpr ⟨a, ha, rfl⟩
  refine Tray.tokens_iff.mpr ⟨(cut f a).ticket i, Finset.mem_image.mpr ⟨_, m, rfl⟩,
    l.n, l.name, l.batch, l.role, fits.1 t ht, fun e => ⟨paid h sup ht e, (l.step e).2⟩,
    fun e => (h t ht _ e).elim, fun e => ⟨fits.2 t ht _ _ e, (l.mark e).2⟩⟩

lemma tier (v : d.Valid) {b x A m} (w : Tier d f b x A m) :
    Tier (deck d f) f b x A m := by
  refine ⟨⟨w.white, ⟨w.width.supports, w.width.current, w.width.le, w.width.upper⟩,
    ⟨?_, w.allowed.fits⟩, ?_, w.gate, w.trim⟩, w.plain⟩
  · filter_upwards [w.plain, w.width.current, w.allowed.fits, w.allowed.valid]
      with i h c fits ok
    exact listed h c fits ok
  · filter_upwards [w.marked] with i h
    exact ⟨⟨h.1.subset, by simpa [Kit.Before, hall, score v] using h.1.before⟩, h.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Anther.Shave
