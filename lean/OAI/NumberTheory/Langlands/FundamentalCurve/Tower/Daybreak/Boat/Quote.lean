module

public import OAI.NumberTheory.Langlands.DaybreakCourse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Far.Slice
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill.Face
import OAI.NumberTheory.Langlands.FundamentalCurve.FarCrossing
import OAI.NumberTheory.Langlands.FundamentalCurve.Stability
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
Generic packet deficiency for a denominator. The far window has reached
its stable bill, so net integration yields the quote exactly.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat

open Level TimeGroup _root_.Filter _root_.Topology ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]

open Berth Ground
open scoped ENNReal

variable [(roof T).ground.LambdaRules] [(roof T).ground.Geometry]
    [(roof T).MillLaws]
variable {X Y : B.R.NG}

namespace Turn

variable (t : Turn T X Y)

private noncomputable abbrev pattern :=
  (Pattern.crossing t.main t.back).pull t.prov.π

omit [(roof T).ground.Geometry] in
private theorem capped (z : (roof T).Z) :
    ∀ᶠ i : Scene T in Far.escape (roof T).ground,
      let x := z / i.jump
      (roof T).wires.Capped (fun _ => ∞)
        (fun χ => ENNReal.ofReal t.m.mult * (roof T).ground.D t.pattern x 1 χ)
        (t.compare x 1) := by
  filter_upwards [eventually_far_disjoint (G:=(roof T).ground) t.q z t.main t.back] with i dj
  rcases t with ⟨q, m, A, C, r, s, _ | _, hp, hw⟩
  · have h := hp.outcome.separate hw.ge 1 (z / i.jump)
    rw [map_one, Profile.right_one] at h
    have bill : hp.bill 1 (z / i.jump) =
        fun χ => ENNReal.ofReal m.mult *
          (roof T).ground.D ((Pattern.crossing C A).pull hp.π) (z / i.jump) 1 χ := by
      funext χ
      rw [← Pattern.crossing_flip, ← Pattern.flip_pull, D_flip]
      rfl
    rw [bill] at h
    exact h dj.symm
  · have h := hp.outcome.separate hw.ge (z / i.jump) 1
    rw [map_one, Profile.right_one] at h
    exact h dj

end Turn

variable [(roof T).CoreScores] [RankQuotients.{0}] [(roof T).CompactLaws]
  [(roof T).CompactReadLaws] [(roof T).Day]

omit [T.Valid] [(roof T).ground.LambdaRules] [(roof T).ground.Geometry]
  [(roof T).MillLaws] [(roof T).CoreScores] in
private theorem echoGap (b : Boat T) (z : (roof T).Z) (i : Scene T)
    (f : Mor X Y) (hf : (roof T).wires.Strict f) :
    gap ⊤ ((b.echo z i).ran ((b.cabin z i).view f)) =
      (roof T).wires.cokernelLength i.pt (Payload.pulse b.P z i) f := by
  have hd : 0 ≤ Payload.pulse b.P z i := mul_nonneg (i.duration_pos _).le (b.P.nonneg _)
  rw [gap, top_inf_eq, Wires.cokernelLength, mul_sub]
  refine congrArg₂ (· - ·) ?_ ((scenePt i).glass_rank hf hd)
  exact ((scenePt i).good_read _).rk_top.trans (by rw [max_eq_left hd, house_mass])

private theorem pricesAt (b : Boat T) (t : Turn T X Y) {F}
    (hd : (roof T).denoms.Has F t.compare) (fit : F ≤ b.P)
    (z : (roof T).Z) :
    ∀ᶠ i : Scene T in Far.escape (roof T).ground,
      gap ⊤ ((b.echo z i).ran ((b.cabin z i).view (t.compare (z / i.jump) 1))) =
        i.duration z * t.pattern z * t.m.mult := by
  have k := (roof T).isDenominator hd
  have hz := isCompact_singleton (X:=(roof T).ground.Z) (x:=z)
  filter_upwards [t.capped z, eventually_far_exact hz k.profile,
    eventually_far_general hz (b:=t.pattern) t.q (Pattern.crossing t.main t.back) rfl,
    Far.eventually_out hz F.isCompact] with i cap exactF exactP out
  have zero : F (z / i.jump / 1) = 0 := by simpa using Pattern.of_notMem (out z rfl)
  obtain ⟨e, w, pole⟩ := k.shield _ _ zero
  have dv := (i.duration_pos z).le
  have pos : 0 ≤ Payload.pulse b.P z i := mul_nonneg dv (b.P.nonneg _)
  rw [echoGap b _ _ _ cap.strict]
  apply (ENNReal.ofReal_eq_ofReal_iff (Wires.cokernelLength_nonneg _ pos cap.strict)
    (mul_nonneg (mul_nonneg dv (t.pattern.nonneg _)) t.m.mult_nonneg)).mp
  rw [(cap.reset ⟨e, w, pole.depth⟩).settled _ _ pos]
  · rw [exactP z rfl, mul_comm, ← ENNReal.ofReal_mul dv,
      ENNReal.ofReal_mul (mul_nonneg dv (t.pattern.nonneg z))]
  · rw [exactF z rfl, ← ENNReal.ofReal_mul dv]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (fit.2 _) dv)

theorem Link.quoted {b : Boat T} {γ} (l : b.Link γ)
    (escape : γ.toFilter ≤ Far.escape (roof T).ground) : b.Quoted := by
  intro X Y t F hd fit
  have left := l.toChannel.gap_net (l.toChannel.top _)
    (l.toChannel.ran (l.rel_roll t))
  have right := Net.pattern (γ:=γ) t.pattern t.m.mult
  have eq : t.pattern.mass * t.m.mult = t.quote := by
    rw [mul_comm, Turn.pattern, Pattern.mass_pull (h:=show Function.Surjective t.prov.π from projOfLE_surjective _)]
    rfl
  rw [eq] at right
  exact le_antisymm (left.le right fun z =>
    ((pricesAt b t hd fit z).filter_mono escape).mono fun _ e => e.le)
    (right.le left fun z =>
      ((pricesAt b t hd fit z).filter_mono escape).mono fun _ e => e.ge)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat
