module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.Screen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberTrace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberGradeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.GaugeIneq
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.AFExact

/-!
# Applying marker determination to chamber reads
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Watch

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

/-- Read a category through an evaluation elsewhere, with a depth scale factor. -/
structure Reader (R : Arith) {S : Arith} (v : S.Place) where
  i : TMap R S
  rank (X) : S.rank (i.g X) = R.rank X
  e : v.Eval
  c : ℝ
  pos : 0 < c

namespace Reader

variable [RankQuotients.{0}] [ChamberGrade] {R S : Arith} {v : S.Place} (r : Reader R v)
    (d : ℝ)

def sys := (r.e.chamber (-(r.c*d)) 0).pull r.i.bundleAF

def screen : Screen R.B where
  S := r.sys d
  mark X t := r.e.mark _ _ (r.c*t) (r.i.bundleAF X)
  continuous X := by
    let A := r.i.bundleAF X
    suffices Continuous (fun t => r.e.mark (-(r.c*d)) 0 t A) from
      this.comp (continuous_const.mul continuous_id)
    rw [continuous_iff_continuousAt]
    intro t
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun t' => |t'-t| * S.rank (S.gen A))
      (fun _ => dist_nonneg) (fun t' => ?_) ?_
    · rw [RankPP.dist_eq]
      exact r.e.dist_mark_le _ _ _ _ _
    · simpa using ((tendsto_id (x := 𝓝 t)).sub_const t).abs.mul_const (S.rank (S.gen A))

def amp (Y : R.B) : Amp (r.screen d) (tRight Y) (R.rank (R.gen Y)) where
  hom := ((r.e.chamberTensor _ _).pull r.i.bundleT).cylHom Y
  mark _ _ := r.e.wire_cyl_mark _ _ _ _ _ _
  scale {X} p := by
    change (r.e.chamber _ _).len (((r.e.chamberTensor _ _).pull r.i.bundleT).cyl Y p) = _
    erw [TensorPP.pull_cyl,RawPP.Length.map_iso_hom,r.e.chamber_len_cyl,mul_comm]
    rw [← r.rank (R.gen Y)]
    rfl

variable {X Y : R.B} (f : Mor X Y)

def image : Sb (S.obj (r.i.bundleAF Y)) := (r.i.c.map (R.obj.map f)).range

theorem range_face :
    (r.screen d).S.map f ⊤ = r.e.face _ _ (r.image f) := by
  let Q := (r.e.Q (-(r.c*d)) 0).toHom
  change (r.e.chamber _ _).map (r.i.bundleAF.map f) ⊤ = Q _
  rw [← Q.app_top, ← Q.app_map]
  congr 1
  change ((v.reduce _ _).map (r.i.c.map (R.obj.map f))).push ⊤ = _
  exact Mor.push_top _ |>.trans ((v.reduce_rightExact _ _).sub_range _).symm

def quotientIso {Z} {g : Mor (R.obj Y) Z}
    (hx : ExactA (R.obj.map f) g) (he : g.Epic) :
    IsoA (r.image f).quot (r.i.c Z) :=
  (r.image f).short.epic.iso (r.i.exactC.map_epic he)
    ((r.image f).ker_proj.trans (r.i.exactC.map_exact hx).range)

variable [TraceKit S]

theorem arrow_len (a : Arrow R.B) :
    a.len (r.screen d).S = R.rank (R.gen a.Y) * max (r.c*d) 0 -
      r.e.trace (r.i.c (R.obj.map a.f).range.quot) (r.c*d) := by
  rw [Arrow.len,r.range_face]
  let q := r.quotientIso a.f (R.obj.map a.f).exact_range
    (R.obj.map a.f).range.short.epic
  change (r.e.chamber _ _).len _ = _
  rw [r.e.len_face,r.e.trace_iso q,← r.rank (R.gen a.Y),width,zero_sub,neg_neg]
  rfl

/-- An arrow presented by a quotient: test for containing a mark. -/
theorem mark_le {Z} {g : Mor (R.obj Y) Z}
    (hx : ExactA (R.obj.map f) g) (he : g.Epic) {b : ℝ} (hb : b ≤ d)
    (h : r.e.trace (r.i.c Z) (r.c*b) = r.e.trace (r.i.c Z) (r.c*d)) :
    (r.screen d).mark Y b ≤ (r.screen d).S.map f ⊤ := by
  rw [r.range_face]
  change r.e.mark _ _ (r.c*b) _ ≤ _
  rw [← sup_eq_left]
  by_contra ne
  have k := (r.e.chamber _ _).strict (lt_of_le_of_ne le_sup_left (Ne.symm ne))
  rw [r.e.len_face,r.e.len_face_sup_mark,zero_sub,neg_neg,
    min_eq_left (mul_le_mul_of_nonneg_left hb r.pos.le),
    r.e.trace_iso (r.quotientIso f hx he),r.e.trace_iso (r.quotientIso f hx he),h] at k
  exact lt_irrefl _ k

set_option backward.isDefEq.respectTransparency.types false in
theorem le_mark {Z} {g : Mor (R.obj Y) Z}
    (hx : ExactA (R.obj.map f) g) (he : g.Epic) {a : ℝ} (ha : a ≤ d)
    (h : r.e.trace (r.i.c Z) (r.c*a) = r.e.trace (r.i.c (R.obj Y)) (r.c*a)) :
    (r.screen d).S.map f ⊤ ≤ (r.screen d).mark Y a := by
  rw [r.range_face]
  change _ ≤ r.e.mark _ _ (r.c*a) _
  rw [← sup_eq_right]
  by_contra ne
  have k := (r.e.chamber _ _).strict (lt_of_le_of_ne le_sup_right (Ne.symm ne))
  rw [r.e.len_marker,r.e.len_face_sup_mark,zero_sub,neg_neg,
    min_eq_left (mul_le_mul_of_nonneg_left ha r.pos.le),
    r.e.trace_iso (r.quotientIso f hx he),h,
    ← r.e.trace_bundle] at k
  exact lt_irrefl _ k

end Reader

namespace Reader

variable [RankQuotients.{0}] [ChamberGrade] {R S S' : Arith}
    [SlopeTensor S] [SlopeTensor S']
    {v : S.Place} {v' : S'.Place} (r : Reader R v) (s : Reader R v')

structure Match : Prop where
  trace (X d) : r.e.trace (r.i.c X) (r.c*d) / r.c = s.e.trace (s.i.c X) (s.c*d) / s.c
  calibrated {a b} : 0 < a → a < b → ∃ g : Gauge R,
    g.Between r.i r.e (r.c*a) (r.c*b) ∧ g.Between s.i s.e (s.c*a) (s.c*b)

namespace Match

variable {r s} (h : Match r s)
include h

omit [RankQuotients.{0}] [ChamberGrade] [SlopeTensor S] [SlopeTensor S'] in
theorem symm : Match s r :=
  ⟨fun X d => (h.trace X d).symm, fun ha hab => (h.calibrated ha hab).imp fun _ => And.symm⟩

theorem traps (d) : Traps (r.screen d) (s.screen d) := by
  intro a b hab
  rcases le_or_gt a 0 with ha|ha
  · obtain ⟨g,_⟩ := h.calibrated one_pos (by norm_num : (1:ℝ) < 2)
    refine ⟨_, _, g.pos, ⟨r.amp d g.B⟩, ⟨s.amp d g.B⟩, fun X => ⟨_,aid _, ?_, ?_⟩⟩
    · rw [PP.map_aid]; exact le_top
    · change _ ≤ s.e.mark _ _ (s.c*a) _
      rw [s.e.mark_eq_top _ _ (mul_nonpos_of_nonneg_of_nonpos s.pos.le ha)]
      exact le_top
  obtain ⟨g,l,u⟩ := h.calibrated ha hab
  refine ⟨_, _, g.pos, ⟨r.amp d g.B⟩, ⟨s.amp d g.B⟩, fun X => ?_⟩
  rcases le_or_gt b d with hb|hb
  · let p := (R.obj X) ◁ₐ g.U.proj
    have : IsBundle (R.obj X) := Bundle.isBundle X
    let f : @Mor R.B (Bundle.of p.ker.obj) (X ⊗ₒ g.B) := p.ker.incl
    refine ⟨_,f,
      r.mark_le d f (g.short _).exact (g.short _).epic hb ?_,
      s.le_mark d f (g.short _).exact (g.short _).epic (hab.le.trans hb)
        (u.trace_tensor_eq s.rank _ (mul_nonneg s.pos.le ha.le))⟩
    exact le_antisymm
      (r.e.trace_mono _ (mul_le_mul_of_nonneg_left hb r.pos.le))
      (ENNReal.ofReal_le_ofReal_iff (r.e.trace_nonneg _ _) |>.mp
        ((r.e.trace_le_loss ..).trans (l.done_tensor _)))
  · refine ⟨X,0, ?_, ?_⟩
    · change r.e.mark _ _ (r.c*b) _ ≤ _
      rw [r.e.mark_eq_bot]
      · exact bot_le
      · rw [width,zero_sub,neg_neg]
        exact max_le (mul_le_mul_of_nonneg_left hb.le r.pos.le)
          (mul_nonneg r.pos.le (ha.trans hab).le)
    · rw [PP.map_zero]
      exact bot_le

theorem arrow (d) (a : Arrow R.B) :
    a.len (r.screen d).S = (r.c / s.c) * a.len (s.screen d).S := by
  rw [r.arrow_len,s.arrow_len]
  have e (c : ℝ) (hc : 0 < c) : max (c*d) 0 = c * max d 0 := by
    rw [mul_max_of_nonneg _ _ hc.le,mul_zero]
  rw [e _ r.pos,e _ s.pos, (div_eq_iff r.pos.ne').mp (h.trace _ d)]
  field_simp [s.pos.ne']

theorem see [RangeAPI] (d) {X : R.B} (t : TestTerm X) :
    (r.screen d).S.len ((r.screen d).see t) =
      (r.c / s.c) * (s.screen d).S.len ((s.screen d).see t) :=
  (h.traps d).see_eq (h.symm.traps d) (div_pos r.pos s.pos) (h.arrow d) t

end Match
end Reader

end OAI.NumberTheory.Langlands.FundamentalCurve.Watch
