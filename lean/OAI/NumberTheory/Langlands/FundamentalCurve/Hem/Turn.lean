module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Split
public import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.Reader.WindowReader
import OAI.NumberTheory.Langlands.PP.TrackBasic

/-! Reader window grading: arrows read in prefixes and suffixes have
the same lengths as in separate windows of the indicated durations. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hem

open ArithmeticIntersections Arith Watch
open scoped unitInterval

variable [RankQuotients.{0}] [ChamberGrade]
  {R S : Arith} {v : S.Place}

private theorem grade_len (e : v.Eval) {d f : ℝ} (t : ℝ) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (ht : 0 ≤ t) (h : t + f ≤ d)
    (T : (e.chamber (-d) 0).Track)
    (hi : T.hi = e.mark (-d) 0 t)
    (lo : T.lo = e.mark (-d) 0 (t + f))
    (w : Arrow S.B) :
    w.len T.rankPP = w.len (e.chamber (-f) 0) := by
  obtain ⟨U, i, g⟩ := e.exists_grade ht
    (show t + width (-f) 0 ≤ width (-d) 0 by
      simpa [width, max_eq_left hd, max_eq_left hf])
  have l : T.lo = U.lo := by rw [lo, g.lo, width, zero_sub, neg_neg, max_eq_left hf]
  rw [PP.Track.ext_marks l (hi.trans g.hi.symm)]
  rw [Arrow.len, Arrow.len, ← i.len_app, i.app_map, i.app_top]

variable (r : Reader R v) {d : ℝ} (hd : 0 ≤ d)

include hd

private theorem last :
    r.e.mark (-(r.c * d)) 0 (r.c * d) = ⊥ := by
  apply r.e.mark_eq_bot
  rw [width, zero_sub, neg_neg, max_eq_left (mul_nonneg r.pos.le hd)]

def roll : Roll R.B where
  S := r.sys d
  mark a := {
    val := fun X => r.e.mark _ _ (r.c * (d * a)) (r.i.bundleAF X)
    stable := fun f => (r.e.mark ..).stable (r.i.bundleAF.map f)
  }
  anti := fun _ _ h _ => r.e.antitone_mark _ _
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hd) r.pos.le) _
  young := PP.Mark.ext fun X => by
    change r.e.mark _ _ (r.c * (d * 0)) _ = ⊤
    rw [mul_zero, mul_zero, r.e.mark_zero]; rfl
  old := PP.Mark.ext fun X => by
    change r.e.mark _ _ (r.c * (d * 1)) _ = ⊥
    rw [mul_one, last r hd]; rfl

theorem early (a : I) (w : Arrow R.B) :
    w.len (before ((roll r hd).mark a)).rankPP =
      w.len (r.sys (d * (1 - (a : ℝ)))) := by
  have cut : r.c * (d * a) + r.c * (d * (1 - (a : ℝ))) = r.c * d := by ring
  exact grade_len r.e _ (mul_nonneg r.pos.le hd)
    (mul_nonneg r.pos.le (mul_nonneg hd (sub_nonneg.mpr a.2.2)))
    (mul_nonneg r.pos.le (mul_nonneg hd a.2.1))
    cut.le (before (r.e.mark _ _ _)) rfl
    (by rw [cut, last r hd]; rfl)
    ⟨_, _, r.i.bundleAF.map w.f⟩

theorem late (a : I) (w : Arrow R.B) :
    w.len (after ((roll r hd).mark a)).rankPP = w.len (r.sys (d * a)) := by
  have cut : 0 + r.c * (d * a) ≤ r.c * d := by
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd a.2.2) r.pos.le
  exact grade_len r.e 0 (mul_nonneg r.pos.le hd)
    (mul_nonneg r.pos.le (mul_nonneg hd a.2.1)) le_rfl cut
    (after (r.e.mark _ _ (r.c * (d * a)))) (r.e.mark_zero _ _).symm
    (by rw [zero_add]; rfl)
    ⟨_, _, r.i.bundleAF.map w.f⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Hem
