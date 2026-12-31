module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Collision
import OAI.NumberTheory.Langlands.AR.Maps
import OAI.NumberTheory.Langlands.BandBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Meters
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Strike
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Split.WildLaw
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ChamberClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Digit.Limit

/-! # Wild loss in changing the cut

Use flatness for strict specialization of the projection
kernel, then the complementary-fraction collision calculation with a
stack profile enlarged to match the width increment.
As in my reading of MS `two:a:pair` in the late-sheet case,
the second prefix is taken on the whole later sheet,
i.e., including its (1−u)-fraction throughout the rest
(outside the chosen phase arc).
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

open Packet Thick Real Digit

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
    {A : Source s Ω D} {C : Chart A} {L : Panel.Law Ω}
    {ν μ : Digits} {v : FinPlace P} {X : Stack K.G}
    {w a l u : ℝ}

namespace Digit

lemma loss (hA : A.Good L) (hc : C.Law) (hn : FitsCut D ν) (hm : FitsCut D μ) (h : ν ≤ μ)
    (step : μ - ν = Finsupp.single v.p a) (X : Stack K.G) (w l u : ℝ) :
    let s₀ := jet C v ν X.band w l u
    let i := (project C v ν μ l u).push s₀
    i ≤ jet C v μ X.band w l u ∧
      rk s₀ - rk i = rk (s₀ ⊓ A.ar.sp v (C.digit ν v.p a) l u) := by
  intro s₀ i
  refine ⟨A.ar.sp_natural _ _ (hc.proj_mark hn hm h _).le l u, ?_⟩
  have ker : (A.ar.gen.map (C.proj ν μ)).ker = C.digit ν v.p a := by
    rw [hc.proj_ker hn hm h, step]
    exact (hc.meter hn).pack_single ..
  have flat : A.ar.Flat := hA.tower.flat 0
  rw [← ker, (flat.strict _).sp_ker]
  exact sub_eq_iff_eq_add'.mpr ((len _).sb_push_add (project C v ν μ l u) s₀).symm

lemma size (hA : A.Good L) (hc : C.Law) (hn : FitsCut D ν)
    (hx : X.Valid (r.phase v) (r.phase v).L)
    (hw : 0 ≤ w) (h : l ≤ u)
    (anchor : X.total w * logPrime r.anchor ≤ D)
    (room : X.total w * paperA r v ≤ rest D ν) :
    rk (jet C v ν X.band w l u) = X.total w * (X.r - X.l) * (u - l) := by
  obtain ⟨cheap, fits⟩ := affordable (Split.total_veil hx hw) anchor room
  rw [jet, A.ar.rk_sp, max_eq_left (sub_nonneg.mpr h),
    (hubAPI hA hc hn v).rk_mark cheap fits, Split.total_mass hx hw, mul_comm]

lemma pos (r : Request K P) (v : FinPlace P) : 0 < paperA r v :=
  div_pos (lt_of_lt_of_le (by norm_num) (r.label_valid v).L_bound)
    (Nat.cast_pos.mpr (r.label_valid v).e_pos)

lemma crude {b : ℝ} (l u : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) :
    b * a * (exp u - exp l) ≤ b * (u - l) * a * exp u := by
  have h := add_one_le_exp (l - u)
  rw [exp_sub, le_div_iff₀ (exp_pos _)] at h
  have f : exp u - exp l ≤ (u - l) * exp u := by linarith
  exact (mul_le_mul_of_nonneg_left f (mul_nonneg hb ha)).trans_eq (by ring)

lemma estimate (hA : A.Good L) (hc : C.Law) (hn : FitsCut D ν)
    (hx : X.Valid (r.phase v) (r.phase v).L)
    (hw : 0 < w) (ha : 0 ≤ a) (h : l ≤ u) {B : ℝ}
    (shape : B * paperA r v = X.total w * paperA r v + a)
    (anchor : B * logPrime r.anchor ≤ D)
    (room : B * paperA r v ≤ rest D ν) :
    let meet := rk (jet C v ν X.band w l u ⊓ A.ar.sp v (C.digit ν v.p a) l u)
    let bound := X.total w * a * (exp X.r - exp X.l)
    meet ≤ bound ∧ (B * paperA r v * exp X.r ≤ u - l → bound ≤ meet) := by
  rcases ha.eq_or_lt with he | hp
  · simp [← he, (hc.meter hn).low _ le_rfl, A.ar.sp_bot]
  have hb : 0 < X.total w := mul_pos hw hx.card_pos
  have hB : X.total w < B := (mul_lt_mul_iff_left₀ (pos r v)).mp (by
    rw [shape]; exact lt_add_of_pos_right _ hp)
  have posB := hb.trans hB
  let t := X.total w / B
  have ht : t ∈ Set.Ioo 0 1 := ⟨div_pos hb posB, (div_lt_one posB).mpr hB⟩
  have share : t * B = X.total w := div_mul_cancel₀ _ posB.ne'
  have hxB := X.ord_nonneg posB.le
  have veil := Split.total_veil hx hxB
  rw [hx.total_ord] at veil
  have result := complementary hc hn (hubAPI hA hc hn v) posB veil
    ⟨hx.lt.le, by linarith only [hx.short]⟩ (X.support _) anchor room ht h
  have digit : (1 - t) * (B * paperA r v) = a := by
    rw [sub_mul, one_mul, ← mul_assoc t, share, shape, add_sub_cancel_left]
  have original : t * X.ord B = w := by
    rw [Stack.ord, ← mul_div_assoc, share]
    exact hx.ord_total w
  have total (e : ℝ) :
      t * (1 - t) * (B * paperA r v * (B * e)) = X.total w * a * e := by
    rw [← share, ← digit]
    ring
  dsimp only at result
  rw [← Band.profile_mul _ hxB, original, ← paperA, digit, Split.total_cost hx hxB,
    hx.total_ord, total] at result
  exact result

end Digit

public theorem changeCut (hA : A.Good L) (hC : C.Law) (v : FinPlace P) :
    Change C v := by
  intro ν X w a l u hn stack hw ha h b B anchor room H mass μ
  have hx : X.Valid (r.phase v) (r.phase v).L :=
    { stack with short := stack.short.trans ((by norm_num : (1/10 : ℝ) ≤ 1/2).trans
        (r.label_valid v).L_bound) }
  have hb : 0 ≤ b := X.total_nonneg hw.le
  have paid : b * logPrime r.anchor ≤ D := by
    have hB : b ≤ B := le_add_of_nonneg_right (div_nonneg ha (pos r v).le)
    have pn : 0 ≤ logPrime r.anchor :=
      Real.log_nonneg (by exact_mod_cast r.anchor.prop.one_lt.le)
    exact (mul_le_mul_of_nonneg_right hB pn).trans anchor
  have shape : B * paperA r v = b * paperA r v + a := by
    rw [show B = b + a / paperA r v from rfl, add_mul, div_mul_cancel₀ _ (pos r v).ne']
  have paid' := shape.ge.trans room
  have moves := FitsCut.single v.p ha ((le_add_of_nonneg_left
    (mul_nonneg hb (pos r v).le)).trans paid')
  have hm : FitsCut D μ := hn.add moves
  have step : ν ≤ μ := le_add_of_nonneg_right moves.nonneg
  have fits : b * paperA r v ≤ rest D μ := by
    rw [rest_add, Digits.total_single]
    exact le_sub_iff_add_le.mpr paid'
  have src := size hA hC hn hx hw.le h paid (fits.trans (rest_anti D step))
  have dst := size hA hC hm hx hw.le h paid fits
  obtain ⟨incl, delta⟩ := loss (v := v) hA hC hn hm step (add_sub_cancel_left ..) X w l u
  obtain ⟨lo, hi⟩ := estimate hA hC hn hx hw ha h shape anchor room
  refine ⟨hm, incl, src, dst.trans src.symm, delta.le.trans lo, fun deep => ?_, crude _ _ hb ha⟩
  exact delta.trans (le_antisymm lo (hi (by rw [shape]; exact deep)))

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
