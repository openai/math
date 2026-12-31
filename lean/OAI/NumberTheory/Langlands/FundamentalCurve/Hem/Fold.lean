module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.WatchTerm
public import OAI.NumberTheory.Langlands.PP.Track.TrackLength
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-! Grade squeeze for marked PP terms (part 1).

Freeze a mask telling which of the markers are on each side of the grade.
Interpret with this mask in the prefix system (ending at the young edge of
the grade). This outcome is contained in the true marked outcome. Dually
the mask interpretation in the suffix system (cutting at the old edge)
pulls back to a bound from above.

Here and throughout, a younger marker is a *larger* prefix.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hem

open Watch

variable {C : Ac.{0}} {J : Type} {S : RankPP C} {X : C}

abbrev Marked (J : Type) (X : C) := PPTerm (fun _ => J) X
abbrev Plain (X : C) := Marked Empty X

def plain (t : Marked J X) (c : J → Bool) : Plain X :=
  replace (AF.id _) (fun j => if c j then .top else .bot) t

def shape (u : Plain X) (S : RankPP C) : S.pred X := u.eval Empty.elim

def score (u : Plain X) (S : RankPP C) : ℝ := S.len (shape u S)

theorem shape_plain (t : Marked J X) (c : J → Bool) :
    shape (plain t c) S = t.eval (fun j => if c j then ⊤ else ⊥) := by
  rw [shape, plain, eval_replace]
  congr 1
  funext _ j
  split <;> rfl

variable (A : S.Mark)

def before : S.Track := ⟨⊥, A, bot_le⟩

def after : S.Track := ⟨A, ⊤, le_top⟩

theorem before_len (x : (before A).rankPP.pred X) :
    (before A).rankPP.len x = S.len x.val := by
  change S.len x.val - S.len (⊥ : S.pred X) = _
  rw [S.len.bot, sub_zero]

theorem after_len (x : (after A).rankPP.pred X) :
    (after A).rankPP.len x = S.len x.val - S.len (A X) := rfl

variable (t : Marked J X) (c : J → Bool) {z : ∀ {X}, J → S.pred X}

theorem before_le (h : ∀ {X} (j), c j = true → A X ≤ z j) :
    (shape (plain t c) (before A).rankPP).val ≤ t.eval z := by
  rw [shape_plain]
  induction t with
  | var j =>
    rw [PPTerm.eval]
    split
    · exact h j ‹_›
    · exact bot_le
  | top => exact le_top
  | bot => exact le_rfl
  | inf _ _ l r => exact inf_le_inf l r
  | sup _ _ l r => exact sup_le_sup l r
  | map _ _ l => exact sup_le (S.map_mono _ l) bot_le
  | pre _ _ l => exact inf_le_of_left_le (S.pre_mono _ l)

theorem le_after (h : ∀ {X} (j), c j = false → z j ≤ A X) :
    t.eval z ≤ (shape (plain t c) (after A).rankPP).val := by
  rw [shape_plain]
  induction t with
  | var j =>
    rw [PPTerm.eval, PPTerm.eval]
    split
    · exact le_top
    · exact h j (Bool.eq_false_iff.mpr ‹_›)
  | top => exact le_rfl
  | bot => exact bot_le
  | inf _ _ l r => exact inf_le_inf l r
  | sup _ _ l r => exact sup_le_sup l r
  | map _ _ l => exact le_sup_of_le_left (S.map_mono _ l)
  | pre _ _ l => exact le_inf (S.pre_mono _ l) le_top

def share (A : S.Mark) (p : S.pred X) : ℝ := S.len (p ⊓ A X)

def slice (A B : S.Mark) (p : S.pred X) : ℝ := share A p - share B p

theorem slice_mono {A B : S.Mark} (le : B ≤ A) :
    Monotone (slice (X := X) A B) := by
  have e (p : S.pred X) :
      slice A B p = S.len.gap (p ⊓ A X) (B X) := by
    rw [RawPP.Length.gap, inf_assoc, inf_eq_right.mpr (le X)]
    rfl
  intro p q h
  rw [e, e]
  exact S.mono.gap_mono _ (inf_le_inf h le_rfl)

theorem lower {B : S.Mark} (le : B ≤ A)
    (h : ∀ {X} (j), c j = true → A X ≤ z j) :
    score (plain t c) (before A).rankPP - share B (shape (plain t c) S) ≤
      slice A B (t.eval z) := by
  let p := shape (plain t c) (before A).rankPP
  have up : p.val ≤ A X := p.upper
  have comp : p.val ≤ shape (plain t c) S := by
    rw [shape_plain]
    exact before_le A t c (by intro Y j hj; simp [hj])
  refine le_trans ?_ (slice_mono le (before_le A t c h))
  change _ ≤ slice A B p.val
  rw [score, before_len, slice, share, share, inf_eq_left.mpr up]
  exact sub_le_sub le_rfl (S.mono (inf_le_inf comp le_rfl))

theorem upper {B : S.Mark} (le : B ≤ A)
    (h : ∀ {X} (j), c j = false → z j ≤ B X) :
    slice A B (t.eval z) ≤
      score (plain t c) (after B).rankPP -
        (score (plain t c) S - share A (shape (plain t c) S)) := by
  let p := shape (plain t c) (after B).rankPP
  have lo : B X ≤ p.val := p.lower
  have comp : shape (plain t c) S ≤ p.val := by
    rw [shape_plain]
    exact le_after B t c (by intro Y j hj; simp [hj])
  refine (slice_mono le (le_after B t c h)).trans ?_
  rw [slice, score, after_len]
  change share A p.val - share B p.val ≤
    S.len p.val - S.len (B X) - S.len.gap (shape (plain t c) S) (A X)
  rw [sub_right_comm, share, share, inf_eq_right.mpr lo]
  exact sub_le_sub ((sub_sub_cancel _ _).symm.trans_le
    (sub_le_sub le_rfl (S.mono.gap_mono _ comp))) le_rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Hem
