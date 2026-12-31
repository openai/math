module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Vary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Good
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Trace

/-! Lengths cross-covary: a cheap gauge Lag test. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open Area Filter
open scoped Topology

lemma meet_link [Grid L] {U V}
    (e : (D.spot U).Eval) (y : (D.spot V).Eval) (z : L.Z)
    (link : z • D.inlet U e = D.inlet V y)
    (cont : Continuous (D.inlet V))
    {R : L.Z → Prop} (h : ∀ᶠ w in 𝓝 z, R w) :
    ∀ᶠ p in 𝓝 y, ∃ w : L.Z, w • D.inlet U e = D.inlet V p ∧ R w := by
  have o := (Grid.isOpen (D.inlet U e)).nhds_le z
  rw [link] at o
  refine cont.continuousAt.eventually
    (p := fun b => ∃ w : L.Z, w • D.inlet U e = b ∧ R w) (o ?_)
  rw [Filter.mem_map]
  exact mem_of_superset h fun w t => ⟨w,rfl,t⟩

variable [B.Valid] [T.Valid] [HaveSpectrum] [Grid L] [SlopeTensor B.R] [TotalOnKit B.R]
    [EvalPointKit B.R] [Wind L]
variable {U V : Set L.Pt} (P : D.Playing)
include P

lemma Playing.scale_le (u : Cell U) (v : Cell V)
    {z : L.Z} {e : (D.spot U).Eval} {y : (D.spot V).Eval}
    (link : z • D.inlet U e = D.inlet V y)
    (X) {s} (hs : 0 ≤ s) :
    y.slope ((realizer L).c X) s ≤
      e.slope ((realizer L).c ((gust z).c X)) (z.scale * s) := by
  by_contra! lag
  obtain ⟨r,left,right⟩ := exists_between lag
  obtain ⟨t,st,hi⟩ : ∃ t > s, r < y.slope ((realizer L).c X) t := by
    have h := (y.slope_right ((realizer L).c X) s).tendsto.eventually (lt_mem_nhds right)
    exact ((eventually_mem_nhdsWithin).and h).exists
  obtain ⟨a,sa,at'⟩ := exists_between st
  have z_easy := gust_easy e X z hs sa left
  have y_easy := (SlopeKit.lowerSemicontinuous_slope (D.spot V) ((realizer L).c X) t)
    y r hi
  have meet := meet_link e y z link (P.cont v) z_easy
  have ha := hs.trans_lt sa
  obtain ⟨f,h,p,⟨⟨w,join,lo⟩,high⟩,inside,short⟩ :=
    P.good v (meet.and y_easy) ha at'.le at'
  have covered : (blown w).Covers f e (w.scale * a) :=
    P.full v u ha.le h w e (join.symm ▸ inside)
  have same (Y) : p.slope ((curtain L).c Y) 0 = e.slope ((blown w).c Y) 0 := by
    change _ = e.slope ((realizer L).c ((gust w).c Y)) 0
    erw [← P.read_slope v, ← P.read_slope u, ← join]
    exact L.structured.acts.smul_apply ..
  exact short.not_ge ((blown w).trace_full_of_lag (curtain L) same covered
    (mul_nonneg w.scale_pos.le ha.le) (hs.trans st.le) (X := X) (lo.trans high))

lemma Playing.slope_scale (u : Cell U) (v : Cell V)
    {z : L.Z} {e : (D.spot U).Eval} {y : (D.spot V).Eval}
    (link : z • D.inlet U e = D.inlet V y)
    (X) {s} (hs : 0 ≤ s) :
    e.slope ((realizer L).c ((gust z).c X)) (z.scale * s)
      = y.slope ((realizer L).c X) s := by
  apply le_antisymm _ (P.scale_le u v link X hs)
  have k : z⁻¹ • D.inlet V y = D.inlet U e := by rw [← link,inv_smul_smul]
  refine (P.scale_le v u k _ (mul_nonneg z.scale_pos.le hs)).trans_eq ?_
  obtain ⟨i⟩ := gust_pair z z⁻¹ X
  rw [mul_inv_cancel] at i
  rw [← mul_assoc, ← TimeGroup.scale_mul, inv_mul_cancel, TimeGroup.scale_one, one_mul]
  exact y.slope_iso ((realizer L).c.iso (i.trans (gust_one _).some)) s

lemma Playing.trace_scale (u : Cell U) (v : Cell V)
    {z : L.Z} {e : (D.spot U).Eval} {y : (D.spot V).Eval}
    (link : z • D.inlet U e = D.inlet V y)
    (X s) :
    e.trace ((realizer L).c ((gust z).c X)) (z.scale * s)
      = z.scale * y.trace ((realizer L).c X) s := by
  rcases le_total s 0 with h|h
  · rw [e.trace_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos z.scale_pos.le h),
      y.trace_of_nonpos _ h,mul_zero]
  have t := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := s)
    (e.slope ((realizer L).c ((gust z).c X))) z.scale
  rw [smul_eq_mul,mul_zero,
    e.intervalIntegral_slope _ le_rfl (mul_nonneg z.scale_pos.le h),
    e.trace_of_nonpos _ le_rfl,sub_zero] at t
  rw [← t]
  congr 1
  rw [← y.integral_slope, ← intervalIntegral.integral_of_le h]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h]
  exact fun _ ht => P.slope_scale u v link X ht.1

lemma Playing.reads : D.Reads where
  read v y X s := by
    let x := D.inlet _ y
    have k : (1 : L.Z) • D.inlet _ (D.eye x) = x := by rw [P.sample,one_smul]
    have h := P.trace_scale (P.chosen x) v (y := y) k X s
    rw [TimeGroup.scale_one,one_mul,one_mul,
      (D.eye x).trace_iso ((realizer L).c.iso (gust_one X).some)] at h
    exact h
  scale x z X s :=
    P.trace_scale (P.chosen x) (P.chosen _)
      (by rw [P.sample,P.sample]) X s

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
