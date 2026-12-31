module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungPointCell
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial.DialWatch
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Wire scores via speed watches
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X Y}

open Dial

variable {L} [Stations L] {p : L.Pt}

theorem strict_add {g : Mor X Y} (hf : (s L).StrictAt p f) (hg : (s L).StrictAt p g) :
    (s L).StrictAt p (f+g) := by
  obtain ⟨u,h,rfl⟩ := exhibit hf
  obtain ⟨v,k,rfl⟩ := exhibit hg
  rw [← L.liftArrow_add,strictAt_lift]
  exact h.add p.toPoint.probe k

theorem strict_neg (hf : (s L).StrictAt p f) : (s L).StrictAt p (-f) := by
  obtain ⟨u,h,rfl⟩ := exhibit hf
  rw [← L.liftArrow_neg,strictAt_lift]
  exact h.neg

theorem strict_seq {g : Mor Y Z} (hf : (s L).StrictAt p f) (hg : (s L).StrictAt p g) :
    (s L).StrictAt p (f ≫ₐ g) := by
  obtain ⟨u,h,rfl⟩ := exhibit hf
  obtain ⟨v,k,rfl⟩ := exhibit hg
  rw [← L.liftArrow_seq,strictAt_lift]
  exact h.seq p.toPoint.probe k


variable {u : Mor (W L X).gen (W L Y).gen}

private theorem strict_speed (hu : (W L X).StrictAt (W L Y) p u) (t) :
    (W L X).StrictAt (W L Y) (speed p t) u := by
  rcases le_or_gt t 0 with ht|ht
  · rwa [speed_neg _ ht]
  have a := ((strictAt_lift ..).mpr hu).ok
  have k := ((Stations.reads p hu.rat).prof.pole le_rfl).mp (by simpa using a) t ht.le
  rw [zero_mul] at k
  exact ⟨hu.rat,(mul_eq_zero.mp k).resolve_left ht.ne'⟩


variable {w : Watch L.H} {t : ℝ}

theorem strict_watch (hw : w.read = speed p t) (hu : (W L X).StrictAt (W L Y) p u) :
    (W L X).StrictAt (W L Y) w.read u :=
  hw.symm ▸ strict_speed hu t

theorem rank_watch (hw : w.read = speed p t) (hu : (W L X).StrictAt (W L Y) p u) :
    (s L).q p t (L.liftArrow u) = (len _).rk (w.sp (W L X) (W L Y) u) := by
  rw [w.rank_sp (strict_watch hw hu),hw,obs_q _ _ hu.rat]

variable [Normal L]

theorem q_neg (hf : (s L).StrictAt p f) (t) :
    (s L).q p t (-f) = (s L).q p t f := by
  obtain ⟨u,h,rfl⟩ := exhibit hf
  obtain ⟨w,-,hw⟩ := Normal.watch p t
  rw [← L.liftArrow_neg,rank_watch hw h.neg,rank_watch hw h,
    w.sp_neg (strict_watch hw h),Length.rk_neg]

theorem q_nonneg (hf : (s L).StrictAt p f) (t) :
    0 ≤ (s L).q p t f := by
  obtain ⟨u,h,rfl⟩ := exhibit hf
  obtain ⟨w,-,hw⟩ := Normal.watch p t
  rw [rank_watch hw h]
  exact (len _).rk_nonneg _


theorem q_le (hf : (s L).rat f) (p : L.Pt) (t) :
    (s L).q p t f ≤ (s L).rank f := by
  obtain ⟨u,h,rfl⟩ := hf
  obtain ⟨w,sc,hw⟩ := Normal.watch p t
  rw [obs_q _ _ h,rank_lift, ← hw]
  simpa only [sc,one_mul] using w.regular.obsRank_le h

theorem q_add {g : Mor X Y} (hf : (s L).StrictAt p f) (hg : (s L).StrictAt p g) (t) :
    (s L).q p t (f+g) ≤ (s L).q p t f + (s L).q p t g := by
  obtain ⟨u,h,rfl⟩ := exhibit hf
  obtain ⟨v,k,rfl⟩ := exhibit hg
  obtain ⟨w,-,hw⟩ := Normal.watch p t
  rw [← L.liftArrow_add,rank_watch hw (h.add p.toPoint.probe k),rank_watch hw h,rank_watch hw k,
    w.sp_add (strict_watch hw h) (strict_watch hw k)]
  exact (len _).rk_add_le ..

theorem q_seq {g : Mor Y Z} (hf : (s L).StrictAt p f) (hg : (s L).StrictAt p g) (t) :
    (s L).q p t (f ≫ₐ g) ≤ (s L).q p t f ∧
    (s L).q p t (f ≫ₐ g) ≤ (s L).q p t g := by
  obtain ⟨u,h,rfl⟩ := exhibit hf
  obtain ⟨v,k,rfl⟩ := exhibit hg
  obtain ⟨w,-,hw⟩ := Normal.watch p t
  rw [← L.liftArrow_seq,rank_watch hw (h.seq p.toPoint.probe k),rank_watch hw h,rank_watch hw k,
    w.sp_seq (strict_watch hw h) (strict_watch hw k)]
  exact ⟨(len _).rk_seq_le_left ..,(len _).rk_seq_le_right ..⟩


open Filter _root_.Topology

omit [Normal L] in
theorem closed (g : ℕ → Mor X Y) (hg : ∀ n, (s L).StrictAt p (g n))
    (hf : (s L).rat f)
    (lim : Tendsto (fun n => (s L).rank (g n - f)) atTop (𝓝 0)) :
    (s L).StrictAt p f := by
  obtain ⟨u,h,rfl⟩ := hf
  refine (strictAt_lift ..).mpr ⟨h,le_antisymm ?_ (p.toPoint.read.nonneg _)⟩
  refine ge_of_tendsto lim (Eventually.of_forall fun n => ?_)
  obtain ⟨v,k,e⟩ := exhibit (hg n)
  have r : (W L X).Rat (W L Y) (u-v) := by
    rw [sub_eq_add_neg]; exact h.add k.rat.neg
  have a := p.toPoint.probe.defect_add r k.rat
  rw [sub_add_cancel,k.eq,add_zero] at a
  rw [← e, ← L.liftArrow_sub,rank_lift]
  exact a.trans (by simpa only [one_mul,show u-v = -(v-u) by rw [neg_sub],
    Length.rk_neg] using p.toPoint.probe.defect_le r)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
