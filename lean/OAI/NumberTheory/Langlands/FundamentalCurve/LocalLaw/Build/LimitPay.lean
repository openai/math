module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Charge
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.BoxPad

/-!
# Ordinary-price pay limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
theorem pay_bound {L : Type} [Lattice L] [Ranked L] [Window L] (F : Clip L) (x c) :
    F.pay x c ≤ max c 0 := by
  refine (F.pay_mono _ (le_max_left c 0)).trans ?_
  rw [F.pay_eq, sub_le_self_iff]
  exact (F.fee_zero x).symm.trans_le (F.fee_mono _ (le_max_right ..))

namespace Family

variable (F : Family D) (z : Vec I) (l : List (Label D I)) (c : ℝ)

/-- Width-independent pay limit. -/
def quote := ⨆ w, F.pay w z l c

theorem pay_le (w) : F.pay w z l c ≤ F.quote z l c :=
  le_ciSup (f := fun v => F.pay v z l c) ⟨max c 0, by rintro _ ⟨_,rfl⟩; exact pay_bound ..⟩ w

theorem quote_nonneg : 0 ≤ F.quote z l c :=
  (Clip.pay_nonneg ..).trans (F.pay_le z l c 1)

theorem quote_bound : F.quote z l c ≤ max c 0 :=
  ciSup_le fun _ => pay_bound ..

theorem estimate_one {u w} {i : I} (h : Agree u w i) :
    F.pay u z l c ≤ F.pay w z l c + max c 0 * u i / w i := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (w.pos i)]
  obtain ⟨n, hn⟩ := exists_nat_gt (w i / u i)
  rw [div_lt_iff₀ (u.pos i)] at hn
  induction n generalizing w with
  | zero => push_cast at hn; linarith [w.pos i]
  | succ n ih =>
    rcases le_or_gt (w i) (u i) with k|k

    · exact mul_le_mul ((sub_le_self _ (show 0 ≤ F.pay w z l c from Clip.pay_nonneg ..)).trans
        (pay_bound ..)) k (w.pos i).le (le_max_right ..)
    · let v := w.set i _ (sub_pos.mpr k)
      have s : Split u v w i := ⟨h,w.agree _ _ _, by simp [v]⟩
      have hv : v i < n * u i := by
        push_cast at hn
        linarith only [s.add,hn]
      have a := ih (h.trans s.right.symm) hv
      have b := F.pay_split w z l c s
      rw [← s.add] at b ⊢
      linarith only [a,b]

theorem estimate (u w) :
    F.pay u z l c ≤ F.pay w z l c + ∑ i, max c 0 * u i / w i := by
  classical
  suffices h : ∀ S : Finset I, (∀ i ∉ S, u i = w i) →
      F.pay u z l c ≤ F.pay w z l c + ∑ i ∈ S, max c 0 * u i / w i from h _ (by simp)
  intro S k
  induction S using Finset.induction_on generalizing w with
  | empty =>
    have e : u = w := Vec.ext (funext fun i => k i (by simp))
    simp [e]
  | insert i S hi ih =>
    let v := w.set i _ (u.pos i)
    have e : v i = u i := by simp [v]
    have g : Agree v w i := w.agree _ _ _
    have h : ∀ j ∉ S, u j = v j := by
      intro j hj
      by_cases d : j = i
      · rw [d,e]
      · rw [g j d,k j (by simp [d,hj])]

    rw [Finset.sum_insert hi,← add_assoc]
    have b := F.estimate_one z l c g
    rw [e] at b
    refine (ih v h).trans (add_le_add b (Finset.sum_le_sum fun j hj => ?_))
    rw [g j (ne_of_mem_of_not_mem hj hi)]

theorem tendsto_pay :
    Tendsto (fun w => F.pay w z l c) atTop (𝓝 (F.quote z l c)) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun _ h => .of_forall fun _ =>
    (F.pay_le ..).trans_lt h⟩
  obtain ⟨u,hu⟩ := exists_lt_of_lt_ciSup hb
  have e : Tendsto (fun w : Vec I => ∑ i, max c 0 * u i / w i) atTop (𝓝 0) := by
    have g := tendsto_finsetSum Finset.univ fun i _ =>
      (Vec.tendsto i).const_div_atTop (max c 0 * u i)
    simpa using g
  filter_upwards [e.eventually (gt_mem_nhds (sub_pos.mpr hu))] with w hw
  linarith only [hw, F.estimate z l c u w]


theorem quote_pad {J} [Fintype J] (r : Vec J) (e : I ↪ J)
    (hz : ∀ i, r (e i) = z i) :
    F.quote r (l.map (Label.map e)) c = F.quote z l c := by
  have t : Tendsto (fun w : Vec J => w.along e) atTop atTop :=
    Vec.wide fun i => Vec.tendsto (e i)
  exact tendsto_nhds_unique (F.tendsto_pay ..)
    (((F.tendsto_pay ..).comp t).congr fun w => (F.pad_pay _ _ w _ e (fun _ => rfl) hz _ _).symm)


theorem pay_flow (w) :
    F.pay w z l c * (F.field w).vol =
    ∫ t, F.flow w l (z.sub (t+c)) (z.sub t) :=
  (F.field w).pay_mul _ (F.cost w z) c

theorem pay_lift (w v r : Vec I) (a : I → D) (m : ℝ) (hm : 0 < m)
    (hw : ∀ i, v i = scale (a i) * w i)
    (ha : ∀ i, r i * scale (a i) = m * z i) :
    F.pay v r (l.map (Label.lift a)) (m*c) = m * F.pay w z l c := by
  let p := ∏ i, scale (a i)
  let S (x : I → ℝ) i := scale (a i) * x i
  have sub t : S ⁻¹' r.sub (m*t) = z.sub t := by
    ext x
    have e : r.linear (S x) = m * z.linear x := by
      simp only [Vec.linear,S,Finset.mul_sum,← mul_assoc,ha]
    simp only [mem_preimage,Vec.sub,mem_ofPred,e, ← mul_neg]
    exact mul_le_mul_iff_right₀ hm
  let g t := F.flow v (l.map (Label.lift a)) (r.sub (t+m*c)) (r.sub t)
  have h t : g (m*t) = p * F.flow w l (z.sub (t+c)) (z.sub t) := by
    rw [← sub, ← sub]
    dsimp only [g]
    rw [← mul_add]
    exact F.good.lift _ w.pos _ v.pos a hw l (r.upper _) (r.upper _)

  have k : (∫ t, g (m*t)) = m⁻¹ * ∫ t, g t := by
    simpa [abs_of_pos hm] using Measure.integral_comp_mul_left g m
  have vol : (F.field v).vol = p * (F.field w).vol := by
    simp [F.vol_eq,hw,Finset.prod_mul_distrib,p]
  apply mul_right_cancel₀ (F.field v).pos.ne'
  rw [pay_flow,vol]
  change (∫ t, g t) = _
  rw [← mul_inv_cancel_left₀ hm.ne' (∫ t, g t), ← k]
  simp_rw [h, integral_const_mul, ← pay_flow]
  ring

theorem quote_lift (r : Vec I) (a : I → D) (m : ℝ) (hm : 0 < m)
    (ha : ∀ i, r i * scale (a i) = m * z i) :
    F.quote r (l.map (Label.lift a)) (m*c) = m * F.quote z l c := by
  let stretch (w : Vec I) : Vec I :=
    ⟨fun i => scale (a i) * w i, fun i => mul_pos (scale_pos _) (w.pos _)⟩
  have t : Tendsto stretch atTop atTop :=
    Vec.wide fun i => (Vec.tendsto i).const_mul_atTop (scale_pos _)
  exact tendsto_nhds_unique ((F.tendsto_pay ..).comp t)
    (((F.tendsto_pay ..).const_mul m).congr fun w =>
      (F.pay_lift _ _ _ w (stretch w) r a m hm (fun _ => rfl) ha).symm)

end Family
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
