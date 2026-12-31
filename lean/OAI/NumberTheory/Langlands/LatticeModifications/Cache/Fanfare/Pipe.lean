module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Jitter
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting.Watts.Wick

/-! # Pipe: fresh paths to a passive actor -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open Bench Thread
open scoped Ac

noncomputable section

variable {I : Type} {U : UFrame I} {B : I → Bench} {s : Setting U B}
  [Serre.Available.{0}] {w : s.Watts} {a : thread U B}

local notation "R" => rooms U B

/-- Isomorphisms from unit to actor, with controlled and escaping supports. -/
structure Pipe (w : s.Watts) (a : thread U B) (k : (R).Region) where
  iso : (R).Region → IsoA (s.see (tUnit _)) (s.see a)
  stays (r) : w.vault.holds k (iso r).hom ∧ w.vault.holds k (iso r).inv
  escapes : ∀ᶠ r in (R).tails, w.vault.holds (k \ r) (iso r).hom ∧ w.vault.holds (k \ r) (iso r).inv

namespace Pipe

variable {k : (rooms U B).Region}

lemma exists_pipe (w : s.Watts) (ha : wt a = 1) (hk : (R).Bank k) :
    Nonempty (Pipe w a k) := by
  classical
  let part (r) := if (R).Tiny r then k \ r else k
  have part_bank (r) : (R).Bank (part r) := by
    unfold part; split
    · exact hk.sdiff ‹_›
    · exact hk
  choose iso h g using fun r => w.deep.iso (part_bank r) (w.deep.unit.trans ha.symm)
  refine ⟨⟨iso, fun r => ?_, ?_⟩⟩
  · have i : part r ≤ k := by
      unfold part; split
      · exact sdiff_le
      · exact le_rfl
    exact ⟨w.vault.mono i _ (h r), w.vault.mono i _ (g r)⟩
  · filter_upwards [(R).eventually_tiny] with r hr
    have i : part r = k \ r := ite_eq_left hr
    rw [← i]
    exact ⟨h r, g r⟩

variable (p : Pipe w a k)

lemma escapes_mono {k'} (h : k ≤ k') :
    ∀ᶠ r in (R).tails, w.vault.holds (k' \ r) (p.iso r).hom ∧
      w.vault.holds (k' \ r) (p.iso r).inv := by
  filter_upwards [p.escapes] with r hr
  exact ⟨w.vault.mono (sdiff_le_sdiff_right h) _ hr.1, w.vault.mono (sdiff_le_sdiff_right h) _ hr.2⟩

/-- The scalar ratio of two trivializations across g. -/
def tone (g : Mor a a) (i j : (R).Region) :
    Mor (s.see (tUnit _)) (s.see (tUnit _)) :=
  (p.iso i).hom ≫ₐ s.see.map g ≫ₐ (p.iso j).inv

lemma tone_held (g : Mor a a) (i j : (R).Region) : w.vault.holds k (p.tone g i j) :=
  let b := w.vault.bank k
  b.seq (p.stays i).1 (b.seq (b.map g) (p.stays j).2)

end Pipe

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
