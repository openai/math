module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.MixerRed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Ladder

/-!
# Mixing ladders
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Ladder

variable {R : Arith} {L : ℝ} {P : PrimePlaces R} {s : Set Nat.Primes} {B : Box L}
  {D : Ladder P s B}

lemma mix {ι : Type} [Fintype ι] {d : ι → Ladder P s B} {C : ι → R.Bundle}
    (places : P.ValidOn s) (inf : s.Infinite) (h : ∀ i, (d i).Sound)
    (m : ∀ w, Mixer C (fun i => (d i).F w) (D.F w))
    (steps : ∀ p u w, (m u).obj.Has (m w).obj (fun i => (d i).step p u w) (D.step p u w)) :
    D.Sound where
  places := places
  infinite := inf
  seq hp uv vw := ((steps _ _ _).seq (steps _ _ _)).eq (steps _ _ _)
    fun i => (h i).seq hp uv vw
  comm hp hq uv ut diff := ((steps _ _ _).seq (steps _ _ _)).eq ((steps _ _ _).seq (steps _ _ _))
    fun i => (h i).comm hp hq uv ut diff
  iso hp le := ((m _).has (m _) (steps _ _ _)).isIso fun i => (h i).iso hp le
  vanishes hp le _ _ ab dep := ((m _).red_has (m _) (steps _ _ _) _ _ _).zero
    fun i => (h i).vanishes hp le ab dep
  captures {p u w} hp le := by
    let z := B.upperDepth p (w-u)
    change R.deg (((P.place p).reduce 0 z).map (D.step p u w)).ker.obj =
      (D.F w).deg - (D.F u).deg
    rw [((m _).red_has (m _) (steps p u w) (P.place p) 0 z).ker, Mixer.red_degree,
      (m u).degree_total, (m w).degree_total, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have k : R.deg (((P.place p).reduce 0 z).map ((d i).step p u w)).ker.obj =
        ((d i).F w).deg - ((d i).F u).deg := (h i).captures hp le
    have r : ((d i).F u).rank = ((d i).F w).rank :=
      R.rank_iso ((h i).iso hp le).iso
    rw [k, r]
    ring

private def single (D : Ladder P s B) (C : R.Bundle) (w : ℝ) :
    Mixer (fun _ : Unit => C) (fun _ => D.F w) ((D.amp C).F w) where
  table := ⟨{
    incl := fun _ => aid _
    proj := fun _ => aid _
    diag := fun _ => Mor.aid_seq _
    off := fun ne => False.elim (ne (Subsingleton.elim ..))
    total := by rw [Fintype.sum_unique]; exact Mor.aid_seq _
  }⟩

lemma Sound.amp (h : D.Sound) (C : R.Bundle) : (D.amp C).Sound := by
  apply mix h.places h.infinite (d := fun _ : Unit => D) (fun _ => h) (single D C)
  exact fun _ _ _ _ => (Mor.aid_seq _).trans (Mor.seq_aid _).symm

end Ladder

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
