module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Panel
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Slices
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.LevelTrace
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberTrace
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic

/-!
Projection ranks of wire graph windows.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {v : Place R} (e : v.Eval) (s : Specialization v)
  [s.Good] [RankQuotients.{0}] [TraceKit R] {A B : R.B}

theorem project_trace (d) (f : Mor A B) {x : A.Cut} (hx : A.Rational x) :
    rk ((e.chamber (-d) 0).map f (e.atSp s (-d) 0 x)) =
      e.trace B.obj d - e.trace (Mor.push (C := R.C) f (A.sat x)).quot d := by
  have eqm : (e.chamber (-d) 0).map f (e.atSp s (-d) 0 x) =
      e.face (-d) 0 (Mor.push (C := R.C) f (A.sat x)) := by
    erw [atSp, ← RawPP.Hom.app_map, face, (v.reduce_rightExact ..).sub_push]
    exact congrArg (fun y => e.Q (-d) 0 (Mor.push ((v.reduce (-d) 0).map f) y))
      (s.sp_of_sat (hx := hx) ..)
  erw [eqm, RankPP.rk_eq, e.len_face, e.trace_bundle]
  simp [width]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

variable [RankQuotients.{0}] [ResolutionAPI false]
  [TraceKit B.R] [Spot B.R] {L : T.Level} {X Y : B.R.NG}

namespace DayRead

variable (χ : L.CompactPt) [(B.compact χ.label).canSpec.Good]
  (k : WinRead.Slices χ.read)
include k

theorem graph {f : Mor X Y} (hf : L.wires.Strict f) (d : ℝ) (hd : 0 ≤ d) :
    (k.good d).obs.GoodFn (L.panel f) ∧
    rk ((χ.read d).ran ((χ.read d).sp (L.panel f))) = d * L.wires.score.q χ.pt d f := by
  have s := χ.strictAt_trace (hf.strictAt χ.pt) d
  have proj : ∀ {Z : B.R.N} (g : Mor _ Z),
      rk ((χ.read d).map g ((χ.read d).sp (L.panel f))) =
        χ.eval.atTrace d (B.R.ofN Z).obj -
          χ.eval.atTrace d (Mor.push (C := B.R.C) g ((B.R.ofNG X).graph (B.R.ofNG Y) (B.R.ng.map f))).quot := by
    intro Z g
    change rk ((χ.eval.chamber (-d) 0).map (B.R.nInclT.map g)
      (χ.eval.atSp _ (-d) 0 (L.D.sub.incl (L.panel f)))) = _
    erw [Panel.incl L hf.rat]
    exact χ.eval.project_trace _ d _ s.rat
  have dom := proj bip.fst
  have defect : χ.eval.atTrace d ((B.R.ofNG X).domain (B.R.ofNG Y) (B.R.ng.map f)).quot = 0 := s.eq
  refine ⟨⟨Panel.fn L hf.rat, ?_⟩, (proj bip.snd).trans (χ.obsRank_trace f hd)⟩
  apply (χ.read d).isFn_of_dom_rk
  · apply eq_of_le_of_rk_ge le_top
    change _ ≤ rk ((χ.read d).map _ _)
    erw [dom, (k.good d).rk_top]
    have mb : χ.eval.atTrace d (B.R.ofN (L.house X)).obj = L.unary.mass (L.house X) * max d 0 := by
      rw [← WinRead.rank_map_wire (F := B.R.nInclT) L.D.sub.incl]
      exact χ.eval.trace_bundle _ _
    exact (sub_eq_self.mpr defect).trans (mb.trans (mul_comm ..)) |>.ge
  · erw [(k.good d).rk_sp, (Panel.fn L hf.rat).rk_rel]
    exact (k.good d).rk_top.symm

theorem fn {f : Mor X Y} (hf : L.wires.Strict f) (d : ℝ) (hd : 0 ≤ d) :
    (χ.read d).IsFn ((χ.read d).sp (L.panel f)) :=
  (graph χ k hf d hd).1.sp_fn

theorem grade {f : Mor X Y} (hf : L.wires.Strict f)
    {s t d} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : s + t ≤ d) :
    gap ((χ.read d).image ((χ.read d).sp (L.panel f)) ((χ.read d).mark s (L.house X)))
        ((χ.read d).mark (s + t) (L.house Y)) =
      t * L.wires.score.q χ.pt t f :=
  (k.grade (fn χ k hf) hs ht hd).trans (graph χ k hf t ht).2

variable [L.CoreScores]

private theorem pole (e : IsoA X Y) (he : L.wires.Strict e.hom)
    {d s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : s + t ≤ d)
    (h : (↑(-t) : EReal) ≤ L.wires.score.depth χ.pt e.inv) :
    let U := χ.read d; let F := U.sp (L.panel e.hom)
    U.mark t _ ≤ U.ran F ∧ U.image (U.rev F) (U.mark (s + t) _) ≤ U.mark s _ := by
  rw [EReal.coe_neg] at h
  have hp := ((L.wires.inverse e).pole (he.strictAt _) ht).mp h
  simp only [L.wires.rank_iso e] at hp
  have d0 := (add_nonneg hs ht).trans hd
  have ts : t ≤ s + t := le_add_of_nonneg_left hs
  have td : t ≤ d := ts.trans hd
  dsimp only
  constructor
  · have g := grade χ k he (d := d) (le_refl 0) ht (by simpa using td)
    rw [zero_add, (k.good _).mark_zero', (χ.read d).image_top, gap] at g
    rw [(graph χ k he d d0).2] at g
    apply gap_eq_zero.mp
    rw [gap, inf_comm, (k.good _).rk_mark, Panel.house, ← L.wires.size_iso e, max_eq_left d0,
      max_eq_left ht, max_eq_left (sub_nonneg.mpr td)]
    linear_combination g + hp d td
  · have sd : s ≤ d := (le_add_of_nonneg_right ht).trans hd
    have g := grade χ k he hs ht hd
    have g' := grade χ k he (d := d) (le_refl 0) (add_nonneg hs ht) (by simpa using hd)
    rw [(fn χ k he d d0).gap_image_eq, gap] at g g'
    rw [(k.good _).rk_mark, max_eq_left d0, max_eq_left hs,
      max_eq_left (sub_nonneg.mpr sd), Panel.house] at g
    rw [zero_add, (k.good _).mark_zero', top_inf_eq, (k.good _).rk_top,
      max_eq_left d0, Panel.house] at g'
    apply gap_eq_zero.mp
    rw [gap, inf_comm]
    linear_combination g - g' + hp _ ts

theorem reads {d} (hd : 0 ≤ d) : (χ.cabin d).Reads χ d where
  age_zero _ := (k.good _).mark_zero' _
  older _ _ _ _ h _ := (k.good _).anti h _
  fn hr := fn χ k hr _ hd
  carry hr := k.carry (fn χ k hr)
  view_aid X := by
    change (k.good d).obs.sp (L.panel (aid X)) = _
    rw [Panel.idn, (k.good d).obs.sp_graph]
  view_add {X Y f g} hf hg := by
    change (k.good d).obs.sp (L.panel (f + g)) = _
    rw [Panel.plus L hf.rat hg.rat]
    exact (graph χ k hf d hd).1.sp_plus (graph χ k hg d hd).1
  view_seq {X Y Z f g} hf hg := by
    change (k.good d).obs.sp (L.panel (f ≫ₐ g)) = _
    rw [Panel.seq L hf.rat hg.rat]
    exact (graph χ k hf d hd).1.sp_seq (graph χ k hg d hd).1
  grade hr := grade χ k hr
  pole e he _ := pole χ k e he

end DayRead
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
