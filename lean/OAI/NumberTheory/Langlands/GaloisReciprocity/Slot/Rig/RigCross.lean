module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Rig
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.TurnWindow
import Mathlib.Tactic.Linarith

/-!
# Link squares on windows

This provides the window analogue of `RigArrow`, conditional on the
compatibility `Rig.Shines` of reversal with the two tapes' cross arrows.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

open FundamentalCurve

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {t : Terrain} {L : ℝ}

namespace Rig

variable (r : Rig t P Q L) {A B : ETape P L} {D E X X' Y Y' : t.Frame L}
  {p : Nat.Primes} {a b c d : ℝ}

/-- Opposite windows in this rig. -/
abbrev Lens (p : Nat.Primes) (a b c d : ℝ) :=
  Opposed r.rev (P.place p) (Q.place p) a b c d

/-- Reversal of crosses. -/
structure Shines : Prop where
  cross {A : ETape P L} (hA : A.Valid) {p a b c d i X Y} (w : ℝ)
    (h : r.Lens p a b c d) (hc : Cross p i X Y c d) :
    (Turn.straight r.rev (A.S Y w)).win (Turn.straight r.rev (A.S X w)) h
      (A.cross p X Y w a b) = (r.dual A).cross p X Y w c d

lemma lens (p a b) : r.Lens p a b (-b) (-a) := ⟨r.reflects p, by simp, by simp⟩

variable {r}

lemma Lens.duration (h : r.Lens p a b c d) : d - c = b - a := by
  linarith [h.ad, h.bc]

lemma Lens.ordered (h : r.Lens p a b c d) (hab : a ≤ b) : c ≤ d := by
  linarith [h.duration]

lemma Lens.cross (h : r.Lens p a b c d) {i} {U V : Box L}
    (hu : Cross p i U V a b) : Cross p i U V c d :=
  ⟨hu.band, hu.age, h.ordered hu.le, h.duration.trans_le hu.bound⟩

variable (s : r.Shines) {i : ℤ}
include s

private lemma dst_cross (hA : A.Valid)
    (l : r.Lens p a b c d) (hx : Cross p i X'.val X.val c d) :
    (r.dst A B X).win (r.dst A B X') l ((A.amplify (B.T r.u)).cross p X' X 0 a b) =
      (Q.place p).rgtMap ((r.dual B).T r.u) ((r.dual A).S X' 0) ((r.dual A).S X 0)
        ((r.dual A).cross p X' X 0 c d) := by
  rw [← s.cross hA 0 l hx]
  exact Turn.win_pair ..

variable [Ambient S] [IsDense S] [Fuse.BridgeAPI]

private lemma raw_cross (hA : A.Valid) (hB : B.Valid) (hd : D.val.mass < r.u)
    (l : r.Lens p a b c d) (hx : Cross p i X'.val X.val c d) :
    (Q.reduce p c d).map (r.raw A B D X') ≫ₐ
        Fuse.cross (r.dual A) (r.dual B) D p X' X r.u r.u c d =
      (r.dst A B X).win (r.dst A B X') l ((A.amplify (B.T r.u)).cross p X' X 0 a b) ≫ₐ
        (Q.reduce p c d).map (r.raw A B D X) := by
  unfold raw
  rw [AF.map_seq, AF.map_seq, Mor.seq_assoc, (r.sheet hA hB D).q_cross hx _ hd,
    dst_cross s hA l hx, ← Mor.seq_assoc, ← Mor.seq_assoc]
  congr 1
  have hh := congrArg ((Q.place p).rgtMap ((r.dual B).T r.u) _ _)
    ((r.valid hA).radS_cross (r.mem_uses A p) (r.mem_uses A r.q) hx r.pos.le)
  rw [(Q.place p).rgtMap_seq, (Q.place p).rgtMap_seq, (Q.place p).rgtMap_reduce,
    (Q.place p).rgtMap_reduce] at hh
  exact hh

lemma Setup.cross (h : r.Setup A B D E X Y) (hb : Buffer X' D Y')
    (hx : Cross p i X'.val X.val a b) (hy : Cross p i Y'.val Y.val a b) :
    (r.wire.link A B D E X Y).WindowSquare (r.wire.link A B D E X' Y')
      (P.place p) a b ((A.amplify (B.T r.u)).cross p X' X 0 a b)
      ((B.amplify (A.T r.u)).cross p Y' Y 0 a b) := by
  have l := r.lens p a b
  obtain ⟨f,hf⟩ := (r.src A B D X).win_surjective (r.src A B D X') l
    (Fuse.cross (r.dual A) (r.dual B) D p X' X r.u r.u (-b) (-a))
  obtain ⟨g,hg⟩ := (r.src B A E Y).win_surjective (r.src B A E Y') l
    (Fuse.cross (r.dual B) (r.dual A) E p Y' Y r.u r.u (-b) (-a))
  refine ⟨f, g, ?_, ?_, ?_⟩
  · apply (r.src A B D X).win_injective (r.dst A B X') l
    rw [Turn.win_seq _ (r.src A B D X'), Turn.win_reduce, turn_k, hf,
      Turn.win_seq _ (r.dst A B X), Turn.win_reduce, turn_k]
    exact raw_cross s h.left h.right h.d l (l.cross hx)
  · apply (r.src B A E Y).win_injective (r.dst B A Y') l
    rw [Turn.win_seq _ (r.src B A E Y'), Turn.win_reduce, turn_k, hg,
      Turn.win_seq _ (r.dst B A Y), Turn.win_reduce, turn_k]
    exact raw_cross s h.right h.left h.e l (l.cross hy)
  · apply (r.src A B D X).win_injective (r.src B A E Y') l
    rw [Turn.win_seq _ (r.src B A E Y), Turn.win_reduce, turn_link, hg,
      Turn.win_seq _ (r.src A B D X'), Turn.win_reduce, turn_link, hf]
    exact (h.tr_laws.tr_cross hb.margin h.margin (l.cross hx) (l.cross hy) h.e h.d).symm

end Rig

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
