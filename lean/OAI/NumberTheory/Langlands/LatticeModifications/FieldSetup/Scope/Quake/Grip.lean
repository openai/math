module

public import OAI.NumberTheory.Langlands.Cyc.DiskTag
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.Cyc.CycloBase

/-!
# Quake motion specification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

open Cyc

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {t t' t'' : S.clock.Panel → StringTag p}

/-- Agreement at depth d of a pair, including tag association. -/
structure Grip (d : ℝ) (L : (a.play l t).Pair) (M : (a.play l t').Pair) : Prop
    extends Touch (Fr.ideal p d) L M where
  tag : TagContact d t t'

variable {L : (a.play l t).Pair} {M : (a.play l t').Pair} {d : ℝ}

lemma Grip.symm (h : Grip d L M) : Grip d M L := ⟨h.toTouch.symm, h.tag.symm⟩

lemma Grip.trans {N : (a.play l t'').Pair} (h : Grip d L M) (h' : Grip d M N) : Grip d L N :=
  ⟨h.toTouch.trans h'.toTouch, h.tag.trans h'.tag⟩

lemma Grip.mono (h : Grip d L M) {e : ℝ} (hle : e ≤ d) : Grip e L M :=
  ⟨h.toTouch.mono (Fr.ideal_anti hle), h.tag.mono hle⟩

lemma grip_of_assoc (h : ∀ i, Associated (t i).α (t' i).α) (L : (a.play l t).Pair) :
    ∃ M : (a.play l t').Pair, ∀ d, Grip d L M := by
  obtain ⟨M, hm⟩ := touch_bot_of_assoc h L
  exact ⟨M, fun _ => ⟨hm.mono bot_le, .of_assoc h⟩⟩

abbrev Box (b : (a.profile false).BoxIdx → ℝ) (L L' : (a.play l t).Pair) : Prop :=
  Tags.String.Box (Fr.ideal p) b (L.string false) (L'.string false)

lemma Box.transfer {b} {L' M'} (h : Box b L L') (hL : ∀ i, Grip (b i) L M)
    (hL' : ∀ i, Grip (b i) L' M') : Box b M M' where
  lat j := (((hL _).lat ..).symm.trans (h.lat j)).trans ((hL' _).lat ..)
  aux i := (((hL _).aux ..).symm.trans (h.aux i)).trans ((hL' _).aux ..)

/-- Motion of a quake. `dc` reserves a retained contact depth. -/
structure Engine (a : S.QuakeShape) (actual : ℤ → S.clock.Panel → StringTag p)
    (dc : ℝ) where
  motif : S.clock.Panel → Motif p
  assoc (j i) : Associated ((motif i).tag (Cyc.base p j)).α (actual j i).α
  frozen : Set S.Leg
  concord : a.Concord frozen
  freeze (x y : K p) (i : S.Leg) : i ∈ frozen →
    (motif (.inl i)).tag x = (motif (.inl i)).tag y
  c : ℝ
  positive : 0 < c
  supports (i) : (motif i).Supports c
  retains : dc ≤ c * Cyc.v (Cyc.base p 0)

variable {actual : ℤ → S.clock.Panel → StringTag p} {dc : ℝ}

namespace Engine

abbrev tag (e : Engine a actual dc) (x : K p) := fun i => (e.motif i).tag x

variable (e : Engine a actual dc)


/-- Retagging a virtual disk point to the actual visit. -/
lemma retag {x : K p} (hx : Good x) {j : ℤ} {q : ℝ} (hq : 0 < q)
    (hc : Contact q x (Cyc.base p j)) (L : (a.play l (e.tag x)).Pair) :
    ∃ M : (a.play l (actual j)).Pair, Grip (e.c * q) L M := by
  have h : TagContact (e.c*q) (e.tag x) (actual j) :=
    (Motif.tagContact e.supports hx.disk (good_base p j).disk hc hq.le).trans
      (.of_assoc (e.assoc j))
  have hf (i) (hi : i ∈ e.frozen) :
      Associated (e.tag x (.inl i)).α (actual j (.inl i)).α := by
    unfold tag
    rw [e.freeze x (Cyc.base p j) i hi]
    exact e.assoc ..
  obtain ⟨M, ht⟩ := touch_of_contact (mul_pos e.positive hq) e.concord hf h L
  exact ⟨M, ht, h⟩

end Engine

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
