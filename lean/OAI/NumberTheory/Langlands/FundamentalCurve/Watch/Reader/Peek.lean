module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.Reader.ReaderPlay
import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.Clips
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Marker comparison with cheap gauges

Like Match.play (exact gauges), but using one-sided exactness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Watch.Reader
open ArithmeticIntersections Arith
open scoped Ac

variable {R S S' : Arith} {v : S.Place} {v' : S'.Place}

/-- Scalar trace chart of duration. -/
def ribbon (r : Reader R v) (X : R.C) (d : ℝ) :=
  r.e.trace (r.i.c X) (r.c*d) / r.c

structure Peek (r : Reader R v) (s : Reader R v') : Prop where
  eq (X d) : r.ribbon X d = s.ribbon X d
  approx {a d ε : ℝ} : 0 < a → a ≤ d → 0 < ε → ∃ g : Gauge R,
    s.ribbon g.U.quot a = g.B.rank * a ∧
    s.ribbon g.U.quot d ≤ g.B.rank * (a + ε)

private def band (g : Gauge R) (X : R.B) : R.B :=
  have : IsBundle (R.obj X) := Bundle.isBundle X
  Bundle.of ((R.obj X) ◁ₐ g.U.proj).ker.obj

private def wall (g : Gauge R) (X : R.B) : Mor (band g X) (X ⊗ₒ g.B) :=
  ((R.obj X) ◁ₐ g.U.proj).ker.incl

variable [RankQuotients.{0}] [ChamberGrade] [SlopeTensor S]

private theorem near (r : Reader R v) {a d ε : ℝ} (ha : 0 < a) (had : a ≤ d)
    (g : Gauge R) (X : R.B)
    (l : r.ribbon g.U.quot a = g.B.rank * a)
    (u : r.ribbon g.U.quot d ≤ g.B.rank * (a + ε)) :
    (r.screen d).S.len.dist ((r.screen d).mark (X ⊗ₒ g.B) a)
      ((r.screen d).S.map (wall g X) ⊤) ≤ g.B.rank * (r.c * ε) * Bundle.rank X := by
  have t (Y : R.C) (b) :
      r.e.trace (r.i.c ((R.obj X) ⊗ₒ Y)) b = Bundle.rank X * r.e.trace (r.i.c Y) b :=
    (r.e.trace_iso (r.i.c.iso (tBraid _ _)) b).trans
      (Gauge.eval_trace_tensor_bundle r.rank r.e _ X _)
  have hr (Y : R.B) : Bundle.rank (r.i.bundleAF Y) = Bundle.rank Y :=
    r.rank (R.gen Y)
  have ha' := mul_pos r.pos ha
  have e : r.e.trace (r.i.c g.B.obj) (r.c*a) = g.B.rank * (r.c*a) := by
    exact (r.e.trace_bundle (r.i.bundleAF g.B) _).trans (by
      erw [max_eq_left ha'.le,hr])
  have em := r.le_mark d (wall g X) (g.short _).exact (g.short _).epic had (by
    change _ = r.e.trace (r.i.c ((R.obj X) ⊗ₒ g.B.obj)) _
    rw [t,t,e,(div_eq_iff r.pos.ne').mp l]
    ring)
  rw [RawPP.Length.dist_comm,RawPP.Length.dist_of_le _ em,r.range_face]
  change (r.e.chamber _ _).len (r.e.mark _ _ _ _) - (r.e.chamber _ _).len _ ≤ _
  rw [r.e.len_marker,r.e.len_face,r.e.trace_iso (r.quotientIso (wall g X)
    (g.short _).exact (g.short _).epic),t]
  have hm : Bundle.rank (X ⊗ₒ g.B) = Bundle.rank X * g.B.rank :=
    R.rank_tensor ..
  rw [hr,hm,zero_sub,neg_neg,min_eq_left (mul_le_mul_of_nonneg_left had r.pos.le),
    max_eq_left ha'.le]
  have hn : 0 ≤ Bundle.rank X := R.rank_nonneg _
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ r.pos).mp u)
    hn]

private def plumb (X : R.B) (a : ℝ) : Mor X X :=
  if a ≤ 0 then aid _ else 0

omit [SlopeTensor S] in
private theorem edge (r : Reader R v) {a d : ℝ} (he : ¬ (0 < a ∧ a ≤ d)) (X : R.B) :
    (r.screen d).mark X a = (r.screen d).S.map (plumb X a) ⊤ := by
  unfold plumb
  split
  · next h =>
    rw [PP.map_aid]
    change r.e.mark _ _ (r.c*a) _ = _
    rw [r.e.mark_eq_top _ _ (mul_nonpos_of_nonneg_of_nonpos r.pos.le h)]
    rfl
  · next h =>
    rw [PP.map_zero]
    change r.e.mark _ _ (r.c*a) _ = _
    rw [r.e.mark_eq_bot]
    · rfl
    rw [width,zero_sub,neg_neg]
    exact max_le (mul_le_mul_of_nonneg_left (by grind) r.pos.le)
      (mul_nonneg r.pos.le (not_le.mp h).le)

variable [SlopeTensor S'] {r : Reader R v} {s : Reader R v'} (h : Peek r s)
include h

private theorem clips (d) : Clips (r.screen d) (s.screen d)
    (fun X => max r.c s.c * Bundle.rank X) := by
  intro a ε hε
  by_cases hd : 0 < a ∧ a ≤ d
  · obtain ⟨g,l,u⟩ := h.approx hd.1 hd.2 hε
    refine ⟨_, _, g.pos, ⟨r.amp d g.B⟩, ⟨s.amp d g.B⟩, fun X => ⟨_,wall g X, ?_, ?_⟩⟩
    · refine (near r hd.1 hd.2 g X ((h.eq ..).trans l) ((h.eq ..).trans_le u)).trans ?_
      linarith only [mul_le_mul_of_nonneg_right (le_max_left r.c s.c)
        (show 0 ≤ g.B.rank * ε * Bundle.rank X from
          mul_nonneg (mul_nonneg g.pos.le hε.le) (R.rank_nonneg _))]
    · refine (near s hd.1 hd.2 g X l u).trans ?_
      linarith only [mul_le_mul_of_nonneg_right (le_max_right r.c s.c)
        (show 0 ≤ g.B.rank * ε * Bundle.rank X from
          mul_nonneg (mul_nonneg g.pos.le hε.le) (R.rank_nonneg _))]
  obtain ⟨g,_⟩ := h.approx zero_lt_one le_rfl hε
  refine ⟨_, _, g.pos, ⟨r.amp d g.B⟩, ⟨s.amp d g.B⟩, fun X => ⟨_,plumb _ a, ?_, ?_⟩⟩
  all_goals
    rw [edge _ hd,RawPP.Length.dist_self]
    exact mul_nonneg (mul_nonneg g.pos.le hε.le)
      (mul_nonneg (le_max_of_le_left r.pos.le) (R.rank_nonneg _))

theorem Peek.see [RangeAPI] (d) {X : R.B} (t : TestTerm X) :
    (r.screen d).S.len ((r.screen d).see t) =
      (r.c / s.c) * (s.screen d).S.len ((s.screen d).see t) := by
  refine (clips h d).see (fun a => ?_) t
  rw [r.arrow_len,s.arrow_len]
  have e (c : ℝ) (hc : 0 < c) : max (c*d) 0 = c * max d 0 := by
    rw [mul_max_of_nonneg _ _ hc.le,mul_zero]
  rw [e _ r.pos,e _ s.pos, (div_eq_iff r.pos.ne').mp (h.eq _ d)]
  unfold ribbon
  field_simp [s.pos.ne']

theorem Peek.play [RangeAPI] [R.IsDense] [EvalRank] [v.canSpec.Good] [v'.canSpec.Good]
    {C : Ac.{0}} {V : C → Type} {I : Type} {X : C} (d)
    (F : AF C R.B) (t : PPTrial V I X) (x age) :
    r.play d F t x age = (r.c / s.c) * s.play d F t x age := by
  refine (dense_cuts F).induction_on x
    (isClosed_eq (r.continuous_play d F t age)
      (continuous_const.mul (s.continuous_play d F t age))) ?_
  intro y
  rw [r.play_eq d F t y age age (fun a => (r.screen d).mark _ a) (fun _ _ => rfl),
    s.play_eq d F t y age age (fun a => (s.screen d).mark _ a) (fun _ _ => rfl)]
  exact h.see d _

end OAI.NumberTheory.Langlands.FundamentalCurve.Watch.Reader
