module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Plain
import OAI.NumberTheory.Langlands.CAT0PairingBounds

/-!
# Preparing a scratch block

After applying other transformations, we can clear a scratch area, making
the state pair nonnegatively with both signs of all plain scratch
idempotents. We do it by minimum norm in a halfspace intersection, so that
already obtained lower bounds on tests away from the scratch never decrease.
As for trimming or switching, plain agreement lets us do it simultaneously
in several books.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open PageMatrix

variable {I A R S : Type*} [Ring R]
  [Fintype I] [DecidableEq I] [Fintype A]
  [MetricSpace S] [Zero S]
  (f : R →+* R) (P : SplitBook (Matrix I I R) S) (a : A ↪ I)

structure Dusted (x y : S) : Prop where
  radius : dist y 0 ≤ dist x 0
  pos : ∀ {e}, Plain f e → IsIdempotentElem e → 0 ≤ pairing y (P.pos (box a e))
  neg : ∀ {e}, Plain f e → IsIdempotentElem e → 0 ≤ pairing y (P.neg (box a e))
  improve : ∀ z, (∀ e, Plain f e → IsIdempotentElem e →
    ConeTransverse (P.pos (box a e)) (P.neg (box a e)) z) → pairing x z ≤ pairing y z

theorem exists_dusted [CAT0Cone S] [CompleteSpace S] (x : S) :
    ∃ y, Dusted f P a x y := by
  obtain ⟨y, hr, hi, hy⟩ := exists_better (fun z =>
    ∀ e, Plain f e → IsIdempotentElem e →
      ConeTransverse (P.pos (box a e)) (P.neg (box a e)) z) x
  refine ⟨y, hr, ?_, ?_, hi⟩
  · intro e hp he
    refine hy _ fun z hz => ?_
    rw [pairing_comm, (hz e hp he).left]
  · intro e hp he
    refine hy _ fun z hz => ?_
    rw [pairing_comm, (hz e hp he).right]

variable {f P a} {x y : S}

theorem MatchPlain.dusted {Q : SplitBook (Matrix I I R) S} (h : MatchPlain f P Q)
    (hs : Dusted f P a x y) :
    Dusted f Q a x y := by
  refine ⟨hs.radius, ?_, ?_, ?_⟩
  · intro e hp he
    rw [← h.pos (hp.box a) (he.map _)]
    exact hs.pos hp he
  · intro e hp he
    rw [← h.neg (hp.box a) (he.map _)]
    exact hs.neg hp he
  · intro z hz
    refine hs.improve z fun e hp he => ?_
    rw [h.pos (hp.box a) (he.map _), h.neg (hp.box a) (he.map _)]
    exact hz e hp he

namespace Dusted

open Langlands

variable [CAT0Cone S] {D : Type*} [Fintype D] {d : D ↪ I}
  (hs : Dusted f P a x y)
include hs

theorem pos_box (had : Apart a d) {e : Matrix D D R} (he : IsIdempotentElem e) :
    pairing x (P.pos (box d e)) ≤ pairing y (P.pos (box d e)) :=
  hs.improve _ fun _ _ h =>
    P.pos_transverse (h.map _) (he.map (box d)).vreg (had.box_mul ..)

theorem pos_zone [DecidableEq A] (had : Apart a d) :
    pairing x (P.pos (zone d)) ≤ pairing y (P.pos (zone d)) :=
  hs.improve _ fun _ _ h =>
    P.pos_transverse (h.map _) (zone_idem d).vreg (had.orth.of_sub (box_sub a h)).mul

theorem neg_zone [DecidableEq A] (had : Apart a d) :
    pairing x (P.neg (zone d)) ≤ pairing y (P.neg (zone d)) :=
  hs.improve _ fun _ _ h =>
    P.neg_transverse (h.map _) (zone_idem d).vreg (had.orth.of_sub (box_sub a h)).rev

theorem column [DecidableEq D] {c : Matrix I D R} (hc : CSplit c)
    (hac : prj (R := R) a * c = 0) :
    pairing x (P.cpos c) ≤ pairing y (P.cpos c) := by
  refine hs.improve _ fun _ _ h => P.cpos_transverse (h.map _) hc.reg ?_
  rw [box_eq, Matrix.mul_assoc, hac, Matrix.mul_zero]

end Dusted

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
