module

public import OAI.NumberTheory.Langlands.FundamentalCurve.EnvelopeSupply
public import OAI.NumberTheory.Langlands.WindowDepth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.TransverseBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchCharge
import OAI.NumberTheory.Langlands.ArrowBasic

/-!
# Realized source slopes of an envelope into a wire
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}


variable {L : T.Level} {u : L.H.Isogeny}

open _root_.MeasureTheory Tower.Level

private theorem neutral (X : B.R.NG) :
    ((i L).bundle (L.wire X)).Neutral :=
  Bundle.neutral_iff.mpr ((B.R.neutral_ofNG X).obj.of_iso ((L.horiz false).realize.ciso X))

private theorem sum [L.CompactLaws] (V) {f : L.CompactPt → ℝ} (hf : Continuous f) :
    L.orbitSum V f = ∑ v ∈ V, ∫ e, f (L.compactPt v e) ∂(B.compact v).law := by
  unfold Tower.Level.orbitSum
  exact Finset.sum_congr rfl (fun v _ => by
    rw [L.compactLaw_eq_map, integral_map (L.continuous_compactPt v).measurable.aemeasurable
      hf.aestronglyMeasurable])

public theorem slopes [B.Valid] [T.Valid] [HaveCompact] [TotalOnKit B.R]
    [SlopeKit B.R] [Spot B.R] (V)
    {f g : L.CompactPt → ℝ} (cf : Continuous f) (cg : Continuous g)
    (fp : ∀ x, 0 ≤ f x) (gp : ∀ x, 0 ≤ g x)
    (off : ∀ x : L.CompactPt, x.label ∉ V → g x = 0)
    (wire : ∃ X, u.tgt = L.wire X) (d : L.Envelope u f g) :
    ((L.horiz false).realize.bundle u.src).SlopesIn
      (-L.orbitSum V g) (-L.orbitSum V f) := by
  rw [sum V cf,sum V cg]
  let D := (i L).c u.loss
  let W := (i L).bundle u.tgt
  have : IsTorsion D :=
    ⟨((i L).g.map_isZero (IsTorsion.zero (X := u.loss))).of_iso ((i L).fiber.app _)⟩
  have n : W.Neutral := by
    obtain ⟨X,h⟩ := wire
    unfold W
    rw [h]
    exact neutral X
  have ex : ShortExactA u.f u.f.range.proj :=
    ⟨u.monic,u.f.exact_range,u.f.range.proj_epic⟩
  have z : residual B.compact D = 0 := by
    unfold Arith.residual D
    rw [(i L).deg_eq]
    exact (L.transverse_eq u.loss).symm.trans d.pure
  refine Toll.slopes (U := (i L).bundle u.src) (D := D)
    (charge (HaveCompact.coprime B) (HaveCompact.weight B)
      (fun v => cf.comp (L.continuous_compactPt v))
      (fun v => cg.comp (L.continuous_compactPt v))
      ?_ z V (fun v h => funext (fun e => off _ (by rwa [L.label_compactPt]))))
    ((i L).exactC ex) n
  intro v e
  let x := L.compactPt v e
  have lo := (x.test_lower ..).mp (d.lower x)
  have hi := (x.test_upper u (gp x)).mp (d.upper x)
  rw [L.trace_compactPt,L.trace_compactPt] at lo
  rw [CompactPt.done_iff_trace] at hi
  simp only [x,L.trace_compactPt] at hi
  exact ⟨fp _,gp _,lo.symm.trans ((e.trace_bundle W (f x)).trans
      (by rw [max_eq_left (fp x)]; rfl)),
    (e.done_iff_trace ..).mpr hi⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

