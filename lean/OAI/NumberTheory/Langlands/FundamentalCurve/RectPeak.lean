module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wander.PeakEscape
public import OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene
public import OAI.NumberTheory.Langlands.LevelActionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-! # A rectangular peak -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet Wander
open scoped Ac

private lemma square_through {R : Arith} {a : R.C → ℝ} {c}
    (p : IsProbe a c) (s : Spectator a)
    {X : R.C} {U V : Sb X} [IsBundle U.quot] [IsBundle V.quot]
    (h : c * R.rk V.quot ≤ a (U ⊔ V).quot) :
    c * R.rk V.quot ^ 2 ≤ a ((U ⊔ V).quot ⊗ₒ (U ⊔ V).quot) := by
  have r := p.read
  have e : readGap a U V = 0 := le_antisymm
    (by rw [r.gap_eq, p.bundle, sub_nonpos]; exact h) (r.gap_nonneg _ _)
  have sp (W : Sb X) : a (V.wall W).quot = a W.quot * R.rk V.quot := by
    rw [r.iso (V.wallQuot W), r.iso (tBraid ..), s]
  have e' : readGap a (V.wall U) (V.wall V) = 0 := by
    rw [r.gap_eq, ← Sb.wall_sup, sp, sp, ← sub_mul, ← r.gap_eq, e, zero_mul]
  have t := r.gap_triangle (U.wall U) (V.wall U) (V.wall V)
  rw [r.gap_wall s U, e', e, zero_mul, add_zero, r.gap_eq, sp, p.bundle,
    ← Sb.wall_sup₂, r.iso (Sb.wallQuot ..), sub_nonpos] at t
  rwa [sq, ← mul_assoc]

namespace BeamScene

variable [SingleLevelActionAPI] [RectangleTheory]
    {B : Base} [Ambient B.R] [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L} {l : t.Label G} {m : PrimeMotion B.P G}
    (h : BeamScene l m) {w : ℝ} {X A P : Profile G}

local notation "T" => t.T w
local notation "ok" => Good l w

include h

omit [SingleLevelActionAPI] [B.Valid] in
private lemma rect_gap (hx : ok X) (ha : ok A) (hp : ok P)
    (rect : FirstRect X A P) (n : (T).Neutral)
    (y : Point B.R) (x : m.Pt) (e : m.D.restrictSpec y = x.toPoint)
    (q) (eq : m.D.wsp x (X := n.inN) (l.kernel w P) = q) :
    readGap y (J l m w X A) (((T).tensor (T)).sat (jet l m.sample .tape w X T q)) ≤ 0 := by
  have mp := h.mem n hp.lt
  have c : (T).Clear q := eq ▸ h.spec.wsp_clear x mp
  have mq := h.spec.clear_mem (X := n.inN) c
  have e₁ : jet l m.sample .tape w X T q = q.wall (l.kernel w X) :=
    (h.beam (h.good_ok hx)).gen.clear hx.lt.le n c
  rw [e₁, (isSat_wall c.asRat (h.rat hx)).sat_eq]
  have t₁ : readGap y (K l w P) ((T).sat q) = 0 := by
    have z := h.spec.wsp_gap x mp mq
    rw [← e, h.spec.restrict_gap y mp mq,
      h.spec.wsp_fixed x (X := n.inN) (p := q) c, eq, gap_self] at z
    exact (y.spGap_eq (h.rat hp) c.asRat).symm.trans z.symm
  have := h.kb hx
  apply (y.read.gap_triangle _ ((K l w P).wall (K l w X)) _).trans
  rw [readGap_of_le _ (h.rect₁ ha hx hp hx le_rfl rect), zero_add]
  change readGap y _ (Sb.wall _ (K l w X)) ≤ 0
  rw [y.read.gap_wall y.spectator, t₁, zero_mul]

open WireSys.SubRightAct

omit h [SingleLevelActionAPI] [RectangleTheory] in
private lemma corank_aux {R : Arith} {b : R.Bundle} {u} (hu : b.Rational u) :
    R.rk (b.sat u).quot = b.rank - rk u := by
  rw [b.rank_eq_rk, R.rk_exact (b.sat u).short, ← Bundle.rank_fiber, hu.fiber_sat]
  exact (add_sub_cancel_left ..).symm

lemma cost_rect (hx : ok X) (ha : ok A) (hp : ok P)
    (rect : FirstRect X A P) (n : (T).Neutral)
    (y : Point B.R) (x : m.Pt) (e : m.D.restrictSpec y = x.toPoint)
    (split : ∃ z, m.D.wsp x (X := n.inN) (l.kernel w P) ⊔ m.D.wsp z (l.kernel w A) = ⊤) :
    X.mass * (t.mult * P.mass) ^ 2 ≤
      cost (T) (l.kernel w A) (m.D.wsp x (X := n.inN) (l.kernel w P)) := by
  let p := l.kernel w A
  let q := m.D.wsp x (X := n.inN) (l.kernel w P)
  have c : (T).Clear q := h.spec.wsp_clear x (h.mem n hp.lt)
  have mp := h.mem n ha.lt
  have mq := h.spec.clear_mem (X := n.inN) c
  have cp := h.core ha.lt
  have cq := h.level.sampleAction.core_clear n c
  have rp := h.spec.descend_rat mp (h.rat ha)
  have rq := h.spec.descend_rat mq c.asRat
  let f := (m.horiz false).bundle n.inN
  let U := f.sat (m.D.descend p)
  let V := f.sat (m.D.descend q)
  let N := (U ⊔ V).quot
  have rr : m.D.DRecord (X := n.inN) p q N :=
    ⟨mp,mq,rp,rq,⟨IsoA.refl _⟩⟩
  obtain ⟨z,ez⟩ := split
  have tor := (dtors h.spec.toWspLaws rr z (by
    rw [h.spec.wsp_fixed z (X := n.inN) (p := q) c]
    exact ez)).2
  have r : m.H.rk V.quot = t.mult * P.mass := by
    rw [show m.H.rk V.quot = _ from corank_aux rq, h.spec.rk_descend mq, rank_horiz_bundle]
    unfold q
    rw [h.spec.wsp_rank x (h.mem n hp.lt), h.rank hp.lt.le]
    exact sub_sub_cancel _ _
  obtain ⟨a,b,g⟩ := (h.beam (h.good_ok hx)).gap (P₀ := .tape) hx.lt (h.rat hx)
    (X := n.inN) rp rq (h.spec.descend_spec mp) (h.spec.descend_spec mq) cp cq y
  rw [y.spGap_eq a b] at g
  have l₁ := g.trans_le (h.rect_gap hx ha hp rect n y x e q rfl)
  have l₂ := sub_nonpos.mp (nonpos_of_mul_nonpos_right l₁ h.mult_pos)
  rw [show cost (T) p q = _ from dcost h.spec.toWspLaws rr, ← r]
  have okX := h.good_ok hx
  have : IsBundle U.quot := rp.isSat.2
  have : IsBundle V.quot := rq.isSat.2
  exact (square_through (U := U) (V := V)
    (h.band.probe_zero okX _) (h.band.spectator (h.band.zeroGrade okX) _) l₂).trans
      (h.band.paid okX _ (N ⊗ₒ N))

end BeamScene
end OAI.NumberTheory.Langlands.FundamentalCurve
