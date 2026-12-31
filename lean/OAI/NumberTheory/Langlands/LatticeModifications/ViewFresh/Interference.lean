module

public import OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh.Frequency
import OAI.NumberTheory.Langlands.Active.ActiveMore

/-!
# Changing independent multiplier batteries in viewer homogeneous matrices

Intertwining gives intertwining of tests; we need the battery-change arrow
to commute past every coefficient, so give it disjoint support.

Also record two support conveniences: we can assume each test uses tiny
supports, and rich lifting works on any fixed bank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh

open scoped Ac

variable {B : Bench} {H : Heart} {e : B.Eye H} {X Y Z R : B.N} {r b : B.S.Region}

variable {x z : Tone e} {F : Family e Y x.obj z.obj}

theorem Test.mono (h : Test e Y r x z F) (u : r ≤ b) :
    Test e Y b x z F := by
  induction h with
  | const hf hs => exact .const hf (hs.mono u)
  | lin hf hs => exact .lin hf (hs.mono u)
  | add _ _ ih jh => exact .add ih jh
  | seq _ _ ih jh => exact .seq ih jh

theorem Test.shrink (h : Test e Y r x z F) :
    ∃ t, B.S.Tiny t ∧ t ≤ r ∧ Test e Y t x z F := by
  induction h with
  | const hf hs =>
    obtain ⟨t, ht, u, hs⟩ := hs.shrink
    exact ⟨t, ht, u, .const hf hs⟩
  | lin hf hs =>
    obtain ⟨t, ht, u, hs⟩ := hs.shrink
    exact ⟨t, ht, u, .lin hf hs⟩
  | add _ _ ih jh =>
    obtain ⟨_, ht, u, hf⟩ := ih
    obtain ⟨_, hs, v, hg⟩ := jh
    exact ⟨_, ht.sup hs, sup_le u v, .add (hf.mono le_sup_left) (hg.mono le_sup_right)⟩
  | seq _ _ ih jh =>
    obtain ⟨_, ht, u, hf⟩ := ih
    obtain ⟨_, hs, v, hg⟩ := jh
    exact ⟨_, ht.sup hs, sup_le u v, .seq (hf.mono le_sup_left) (hg.mono le_sup_right)⟩

variable {T : B.N}

private theorem turn (g : Arr e R T) (X Y : B.N) :
    e.eval.map (tAssoc X Y R).inv ≫ₐ e.active.wl (X ⊗ₒ Y) g =
      e.active.wl X (e.active.wl Y g) ≫ₐ e.eval.map (tAssoc X Y T).inv := by
  apply (e.eval.iso (tAssoc X Y T)).hom_isIso.cancel_right.mp
  change _ ≫ₐ e.eval.map (tAssoc X Y T).hom = _ ≫ₐ e.eval.map (tAssoc X Y T).hom
  rw [Mor.seq_assoc, Mor.seq_assoc, e.active.wl_assoc, ← Mor.seq_assoc, ← e.eval.map_seq,
      ← e.eval.map_seq, IsoA.inv_hom, IsoA.inv_hom, e.eval.map_aid, e.eval.map_aid,
      Mor.aid_seq, Mor.seq_aid]

theorem Test.intertwine (h : Test e Y r x z F)
    (w : Arr e R (Y ⊗ₒ R)) (v : Arr e T (Y ⊗ₒ T)) (g : Arr e R T)
    (hw : w ≫ₐ e.active.wl Y g = g ≫ₐ v)
    (hg : e.store.Supports b g) (hd : Disjoint r b) :
    F R w ≫ₐ e.active.wl z.obj g = e.active.wl x.obj g ≫ₐ F T v := by
  induction h with
  | const _ hf => exact hf.commute hg hd
  | lin _ hf =>
    rw [linear, linear, Mor.seq_assoc, Mor.seq_assoc, (hf.commute hg hd).eq,
        ← Mor.seq_assoc _ (e.active.wl _ g), turn, Mor.seq_assoc, ← Mor.seq_assoc,
        ← e.active.wl_seq, hw, e.active.wl_seq, Mor.seq_assoc]
  | add _ _ i j => rw [Mor.add_seq, Mor.seq_add, i, j]
  | seq _ _ i j => rw [Mor.seq_assoc, j, ← Mor.seq_assoc, i, Mor.seq_assoc]

/-- Lifting within any bank. -/
theorem lift_bank (hr : e.Rich) (f : Arr e X Y)
    (hb : B.S.Bank b) (hf : e.store.Supports b f) :
    ∃ g : B.Arr X Y, B.s.Supports b g ∧ e.map g = f := by
  obtain ⟨g, rfl⟩ := hr.onto f
  obtain ⟨_, ht, u, hf⟩ := hf.shrink
  obtain ⟨m, hm, hmem, _⟩ := hb.fresh ht
  exact ⟨_, (B.s.supports_move m g).mono (hmem.trans (sup_le u le_rfl)),
    (e.map_move m g).trans (hf.fix hm)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh
