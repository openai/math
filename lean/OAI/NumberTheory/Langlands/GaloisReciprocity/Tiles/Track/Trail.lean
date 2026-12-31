module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Land
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom.Weave
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom.Cascade
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Chain of short hops
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track

open Analysis.Langlands
open Logic.Langlands.Pulse Loom

structure Trail where
  n : ℕ
  b : Fin (n+1) → Band
  c : Fin (n+1) → Band

variable [Scope] [Clock]

structure Trip (o : ∀ [Tick], Arena) (L : ∀ [Tick], Mill)
    (t : ∀ [Tick], Trail) : Prop where
  size : Moderate base (glim ((t.n:ℝ)+1))
  jump (i j : ∀ [Tick], Fin (t.n+1))
      (next : Often (i.val ≤ j.val ∧ j.val ≤ i.val+1)) :
    Jump o L (t.b i) (t.c j)
  pier : Pier o L (t.b (Fin.last _)) (t.c 0)


variable {o : ∀ [Tick], Arena} {L : ∀ [Tick], Mill}
  {C : ∀ [Tick], Climate L.S} {A : ∀ [Tick], Alphabet}
  {D : ∀ [Tick], Drum A} {J : Type} [Fintype J] [Nonempty J]
  {Q : ∀ [Tick], Kit o L D J}

variable [∀ [Tick], AddCommGroup A]

structure Tilt (C : ∀ [Tick], Climate L.S) (Q : ∀ [Tick], Kit o L D J) (ε : HR) : Prop where
  pattern : Often (Pattern D)
  slope {b c : ∀ [Tick], Band} (j : Jump o L b c) : Slope C (Q.R b) (Q.S c) ε

namespace Stock

variable [CornerAPI] [FrameAPI] {κ ε : HR} (h : Stock C Q ε)
include h

omit [CornerAPI] [FrameAPI] [∀ [Tick], AddCommGroup A] in
private lemma gauge : Gauge D C := ⟨h.drum,h.climate⟩

omit [∀ [Tick], AddCommGroup A] in
private lemma makes {b c : ∀ [Tick], Band} (j : Jump o L b c)
    {e : HR} (nn : 0 ≤ e) (bound : 2*charge J ε ≤ e^2) :
    Stitch (ink D.l) e (knot C (Q.R b) (Q.S c)) :=
  stitch h.works h.gauge (h.low j.base) (h.high j.top) (h.align j) nn bound

variable {t : ∀ [Tick], Trail}

private lemma cascade_trip (tilt : Tilt C Q ε) (trip : Trip o L t)
    {e : HR} (nn : 0 ≤ e) (bound : 2*charge J ε ≤ e^2)
    (le : ε ≤ e^2) (me : Moderate base e) :
    gap2 ((Q.S (t.c 0)).center C) ((Q.S (t.c (Fin.last _))).center C) ≤
      50 * ink ((t.n:ℝ)+1) * (13*e)^2 := by
  let s : ∀ [Tick], Fin (t.n+1) → Knot (axis L D C) :=
    fun i => knot C (Q.R (t.b i)) (Q.S (t.c i))
  suffices gap2 (s 0).D (s (Fin.last _)).D ≤ _ by simpa only [s,knot_D] using this
  apply cascade (r:=ink D.l) (shifts h.works h.gauge tilt.pattern) trip.size s me
  · intro i
    have j := trip.jump i i (by pulse; simp)
    exact slant h.works h.gauge (h.high j.top).toRuns (h.makes j nn bound)
      (fun p hp => (neg_le_neg le).trans (tilt.slope j p hp))
  · intro i k next
    simp only [s,knot_D]
    have a := (h.makes (trip.jump i i (by pulse; simp)) nn bound).link
    have b := (h.makes (trip.jump i k next) nn bound).link
    simp only [knot_D] at a b
    exact (gap_triangle ..).trans
      ((add_le_add ((gap_comm ..).trans_le a) b).trans (by linarith))

omit h [Clock] [CornerAPI] [FrameAPI] in
private lemma grows {x : HR} (nn : 0 ≤ x) (l : Limited (x^2)) : Limited x :=
  (l.add limited_one).mono (leO_of_le nn (by nlinarith only [sq_nonneg (x-1)]))

theorem chain (f : Fine D κ ε) {d : ∀ [Tick], Shot} (a : Aim o L d)
    (tilt : Tilt C Q ε) (trip : Trip o L t)
    (fee : Negligible κ (ink ((t.n:ℝ)+1) * ε)) :
    Passes C Q d κ := by
  let r := (56 * (Nat.card J : HR)^2)
  let w := r+r+1
  have lr : Limited r := coefficient _
  have lw : Limited w := (lr.add lr).add limited_one
  let e := (w * ε).sqrt
  have nn : 0 ≤ e := by unfold e; pulse; exact Real.sqrt_nonneg _
  have c : 0 ≤ r := by unfold r; positivity
  have eq : e^2 = w * ε := by
    have p := mul_nonneg (show 0 ≤ w by unfold w; positivity) h.error
    unfold e; pulse [p] with p; exact Real.sq_sqrt p
  have me : Limited e := grows nn (eq.symm ▸ lw.mul f.fee.limited)
  have g := h.cascade_trip tilt trip nn
    (by rw [eq,charge_eq,← mul_assoc]; gcongr; exact h.error; change 2*r ≤ _; unfold w; linarith)
    (by rw [eq]; exact le_mul_of_one_le_left h.error (by unfold w; linarith)) me.moderate

  apply h.lands f a trip.pier
  have j := trip.jump (Fin.last _) (Fin.last _) (by pulse; simp)
  refine tiny_trans ((charge_fee f.fee J).mono (leO_of_le (gap2_nonneg ..) (h.align j).gap_sq)) ?_
  have l : Limited (50*13^2 : HR) := by
    convert limited_std (50*13^2) using 1; pulse; rfl
  rw [gap2_comm]
  rw [mul_pow,eq] at g
  exact ((l.mul lw).moderate.mul_negligible fee).mono
    (leO_of_le (gap2_nonneg ..) (g.trans_eq (by ring)))

end Stock
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
