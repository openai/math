module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Diadem.Match
import OAI.NumberTheory.Langlands.LatticeModifications.CrownDawn

/-!
# Stamps exist, and compatibility with the rear

Opens the way to rear projection etc. via exchange.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

lemma Piece.issue_finite (w : Piece l) (k : ℕ) :
    ∃ d : Stamp w, d.floor = k ∧ d.Fits w.tags ∧ ∀ j, (d.A.N j).isSome := by
  obtain ⟨n, h⟩ := (eventually_all.mpr fun b : w.B =>
    Rise.sip_signet (g := w.rise b) (w.tags b)
      (fun i => ((w.word b).gallery i i.2).tags)
      (fun i => ((w.word b).gallery i i.2).orders)).exists
  choose s eq fits opens fin using h
  exact ⟨⟨s, l.field.sip n, eq, opens, k⟩, rfl, fits, fun j => fin j.1.1 _ _⟩

lemma Piece.issue_stamp (w : Piece l) (k : ℕ) :
    ∃ d : Stamp w, d.floor = k ∧ d.Fits w.tags := by
  obtain ⟨d, e, fit, _⟩ := w.issue_finite k
  exact ⟨d, e, fit⟩

namespace Stamp

variable (d : Stamp w)

lemma spark : ∃ o : d.rattle.Spark d.A, o.Valid := by
  choose o valid using fun b => (d.diadem b).spark (d.opens b)
  exact ⟨⟨fun i => (o i.1).order i.2⟩,
    fun i => (valid i.1).pos i.2,
    fun i => (valid i.1).dvd_left i.2,
    fun i => (valid i.1).dvd_right i.2,
    fun i => (valid i.1).ne i.2,
    fun i => (valid i.1).lt_left i.2,
    fun i => (valid i.1).lt_right i.2⟩

lemma matches_rear : d.rattle.Match d.A (d.ord w.rear) where
  q j := ((d.diadem j.1.1).rattle_match (d.opens j.1.1)).q ⟨j.1.2, j.2⟩
  n j := ((d.diadem j.1.1).rattle_match (d.opens j.1.1)).n ⟨j.1.2, j.2⟩
  depth := rfl

lemma agrees (z) : d.rattle.Agrees (w.scene w.base z) (w.scene w.rear z) :=
  fun j => ((d.diadem j.1.1).rattle_tag (d.opens j.1.1) (z j.1.1) ⟨j.1.2, j.2⟩).symm

lemma tied {z} (x : w.Sites z) :
    d.rattle.Tied (w.strings w.base x) (w.strings w.rear x) :=
  fun i => (d.diadem i.1).rattle_tied (d.opens i.1) (x i.1) i.2

end Stamp
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
