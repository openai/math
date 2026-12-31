module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowDepth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial.DialSpeed
import OAI.Topology.Langlands.Separate

/-!
# Depth rules at horizontal compact points
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial

open Topology.Langlands

open ArithmeticIntersections Arith TimeGroup
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable [L.CompactLaws] [SlopeKit B.R] [EvalPointKit B.R] [Spot B.R]
variable {A D : L.H.Bundle} {f : Mor A.gen D.gen} (x : L.CompactPt)

private theorem read_realize {v} {e : (B.compact v).Eval} (he : L.tangent e = x.point)
    (hf : A.Rat D f) :
    let m := (L.horiz false).realize
    Reads (speed x.pt) A D f
      (e.q (m.bundle A) (m.bundle D) (m.g.map f))
      (e.depth (m.bundle A) (m.bundle D) (m.g.map f)) := by
  intro m
  apply (tracks_map m.toAddMap (coherent_rate e)
    (by simpa only [one_mul] using speed_rate x he) hf).reads
  exact reads_rate e (m.rat hf)

theorem read_window (hf : A.Rat D f) :
    Reads (speed x.pt) A D f (x.q A D f) (x.depth A D f) :=
  read_realize x (tangent_eval x) hf


private theorem translate (acts : L.D.ActsPoint) (z : L.Z) (hf : A.Rat D f) :
    let m := L.D.translate false z
    (∀ t, x.q (m.bundle A) (m.bundle D) (m.g.map f) (scale z * t) = (z • x).q A D f t) ∧
      x.depth (m.bundle A) (m.bundle D) (m.g.map f) = ↑(scale z) * (z • x).depth A D f := by
  intro m
  exact (tracks_map m.toAddMap (coherent_speed x.pt) (speed_translate acts x.pt z) hf).scale
    (scale_pos z) (read_window (z • x) hf) (read_window _ (m.rat hf))

private theorem pole (hf : A.Rat D f) {t : ℝ} (ht : 0 ≤ t) :
    -↑t ≤ x.depth A D f ↔ x.Done (A.domain D f).quot t := by
  rw [(read_window x hf).prof.pole ht, Tower.Level.CompactPt.Done, done_flat _ _ ht]
  simp only [Bundle.obsDefect,speed_rate x (tangent_eval x)]


private theorem cont (hf : A.Rat D f) :
    Continuous (fun p : L.CompactPt × ℝ => p.1.q A D f p.2) := by
  refine continuous_prod_real_mono (fun p : L.CompactPt => p.q A D f) ?_ (fun p => p.eval.spot.q_continuous ..)
    (fun p => p.eval.spot.q_mono ..)
  intro t
  simp only [(read_window _ hf).rank,Bundle.obsRank]
  exact (speed_continuous_compact ..).sub (speed_continuous_compact ..)


variable [ResolutionAPI false]

omit [L.CompactLaws] [SlopeKit B.R] [EvalPointKit B.R] in
private theorem nrat {v} (e : (B.compact v).Eval) (h : ¬ A.Rat D f) :
    let m := (L.horiz false).realize
    e.depth (m.bundle A) (m.bundle D) (m.g.map f) = ⊥ := by
  intro m
  by_contra k
  exact h (((L.D.sub.horiz_valid false (by simp)).cutExact.rat_iff ..).mp
    (e.spot.depth_rat k))


theorem window (acts : L.D.ActsPoint) : L.WindowDepth where
  strictAt_iff x {A D} f := by
    by_cases h : A.Rat D f
    · simpa only [speed_neg _ le_rfl] using (read_window x h).strict h
    · rw [Tower.Level.CompactPt.depth,nrat _ h]
      exact iff_of_false (fun k => h k.rat) (not_le.mpr (by simp))
  pole x _ _ _ h _ ht := pole x h ht
  q_pos x _ _ _ h _ ht := by
    rw [(read_window x h).rank,Bundle.obsRank,speed_compact _ ht,speed_compact _ ht,sub_div]
  q_zero x _ _ _ h := by
    rw [(read_window x h).rank,speed_neg _ le_rfl]
  continuous_q h := cont h
  depth_of x v e he A D f := by
    by_cases h : A.Rat D f
    · exact ((read_window x h).unique (read_realize x he h)).2
    · rw [Tower.Level.CompactPt.depth,nrat _ h,nrat _ h]
  q_of x _ _ he _ _ _ h := ((read_window x h).unique (read_realize x he h)).1
  depth_translate x z _ _ _ h := (translate x acts z h).2
  q_translate x z _ _ _ h t := (translate x acts z h).1 t

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial
