module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.VarAPI
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Continuity of cell profits from pressure continuity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology

variable {X : Type*} [TopologicalSpace X]
variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ}

variable (G : FlagChain L n)

private lemma isolate (D : Degree L) (h : ∀ i, D (G.cut i) ≠ ⊥)
    (i : Fin n) (t ε : ℝ) (hε : 0 < ε) :
    ∃ p : Fin n → ℝ, Monotone p ∧ p i = t ∧
      (∑ j ∈ Finset.univ.erase i, (piece G D h j).profit (p j)) -
        (∑ j, if j < i then (piece G D h j).total - p j * G.mass j else 0) < ε := by
  let d := piece G D h
  let p (N : ℝ) (j) := if j < i then -N else if j = i then t else N
  let tail (N : ℝ) (j) :=
    (d j).profit (p N j) - (if j < i then (d j).total - p N j * G.mass j else 0)
  have hc j (hj : j ≠ i) : Tendsto (fun N => tail N j) atTop (𝓝 0) := by
    by_cases hj' : j < i
    · have hc := ((d j).tendsto_profit_atBot.comp tendsto_neg_atTop_atBot).sub_const (d j).total
      rw [sub_self] at hc
      refine hc.congr' (.of_forall (fun N => ?_))
      simp only [tail, p, ite_eq_left hj', Function.comp_apply, G.rk_top_cell]
      ring
    · simpa [tail, p, hj', hj] using (d j).tendsto_profit_atTop
  let s := Finset.univ.erase i
  have hs : Tendsto (fun N => ∑ j ∈ s, tail N j) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun j hj => hc j (Finset.mem_erase.mp hj).1)
  obtain ⟨N, hb, hN⟩ := ((eventually_ge_atTop |t|).and (hs.eventually (gt_mem_nhds hε))).exists
  refine ⟨p N, ?_, by simp [p], ?_⟩
  · obtain ⟨lo, hi⟩ := abs_le.mp hb
    intro a b hab
    unfold p
    split_ifs <;> first | assumption | exact le_rfl | exact lo.trans hi | omega
  · rw [← Finset.add_sum_erase Finset.univ (fun j => if j < i then
      (piece G D h j).total - p N j * G.mass j else 0) (Finset.mem_univ i),
      ite_eq_right (lt_irrefl i), zero_add, ← Finset.sum_sub_distrib]
    exact hN

private theorem continuous_piece_left (D : X → Degree L)
    (h : ∀ x i, D x (G.cut i) ≠ ⊥)
    (tot : ∀ i, Continuous (fun x => (piece G (D x) (h x) i).total))
    (press : ∀ p, Monotone p → Continuous (fun x => G.pressure (D x) p))
    (i : Fin n) (t : ℝ) :
    Continuous (fun x => (piece G (D x) (h x) i).profit t) := by
  let d x := piece G (D x) (h x)
  let pre (i : Fin n) (p : Fin n → ℝ) x :=
    ∑ j, if j < i then (d x j).total - p j * G.mass j else 0
  let tail (i : Fin n) (p : Fin n → ℝ) x := ∑ j ∈ Finset.univ.erase i, (d x j).profit (p j)
  let w p x := G.pressure (D x) p
  have hi i (p : Fin n → ℝ) x : (d x i).profit (p i) ≤ w p x - pre i p x :=
    le_sub_iff_add_le'.mpr (G.slice_le_pressure _ p (h x) i)
  have lo i p x : w p x - tail i p x ≤ (d x i).profit (p i) := by
    unfold tail
    rw [sub_le_iff_le_add, Finset.add_sum_erase _ (fun j => (d x j).profit (p j)) (Finset.mem_univ i)]
    exact G.pressure_le_slices _ _ (h x)
  have upper i t : UpperSemicontinuous (fun x => (d x i).profit t) := by
    intro x
    refine (upperSemicontinuousAt_iff (f := fun z => (d z i).profit t) (x := x)).mpr ?_
    intro y hy
    obtain ⟨p, hp, rfl, hb⟩ := isolate G _ (h x) i t _ (sub_pos.mpr hy)
    change tail i p x - pre i p x < y - (d x i).profit (p i) at hb
    have c : Continuous (pre i p) := by
      refine continuous_finsetSum _ (fun j _ => ?_)
      split <;> first | exact (tot j).sub continuous_const | exact continuous_const
    have e : w p x - pre i p x < y := by linarith only [hb, lo i p x]
    filter_upwards [((press p hp).sub c).continuousAt.eventually (gt_mem_nhds e)] with z hz
    exact lt_of_le_of_lt (hi i p z) hz
  rw [continuous_iff_lower_upperSemicontinuous]
  refine ⟨fun x => lowerSemicontinuousAt_iff.mpr (fun y hy => ?_), upper i t⟩
  obtain ⟨p, hp, rfl, hb⟩ := isolate G _ (h x) i t _ (sub_pos.mpr hy)
  change tail i p x - pre i p x < (d x i).profit (p i) - y at hb
  have ht : UpperSemicontinuous (tail i p) := upperSemicontinuous_sum (fun j _ => upper j _)
  have c : UpperSemicontinuous (fun z => -(w p z) + tail i p z) :=
    (press p hp).neg.upperSemicontinuous.add ht
  filter_upwards [upperSemicontinuousAt_iff.mp (c x) (-y)
    (by linarith only [hb, hi i p x])] with z hz
  change y < (d z i).profit (p i)
  linarith only [hz, lo i p z]

theorem continuous_piece (D : X → Degree L)
    (h : ∀ x i, D x (G.cut i) ≠ ⊥)
    (tot : ∀ i, Continuous (fun x => (piece G (D x) (h x) i).total))
    (press : ∀ p, Monotone p → Continuous (fun x => G.pressure (D x) p))
    (i : Fin n) :
    Continuous (fun z : X × ℝ => (piece G (D z.1) (h z.1) i).profit z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  let f x := (piece G (D x) (h x) i).profit
  have mid := (continuous_piece_left G D h tot press i z.2).comp
    (continuous_fst (Y := ℝ))
  let err (w : X × ℝ) := |w.2 - z.2| * rk (⊤ : G.Cell i)
  have he : Continuous err := (continuous_snd.sub continuous_const).abs.mul continuous_const
  have lo := (mid.sub he).tendsto z
  have hi := (mid.add he).tendsto z
  have e : err z = 0 := by simp [err]
  rw [Pi.sub_apply, e, sub_zero] at lo
  rw [Pi.add_apply, e, add_zero] at hi
  have hbound (w : X × ℝ) : f w.1 z.2 - err w ≤ f w.1 w.2 ∧
      f w.1 w.2 ≤ f w.1 z.2 + err w := by
    have hle : |f w.1 w.2 - f w.1 z.2| ≤ err w := Degree.abs_profit_sub_le ..
    constructor <;> linarith only [abs_le.mp hle]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    (fun w => (hbound w).1) (fun w => (hbound w).2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scenario certificates force continuity, jointly on the admissible prices. -/
lemma Certificate.continuous_mono {W : E → Price n → ℝ}
    {D e y c A penalty}
    (h : Certificate W D e y c A penalty) :
    ContinuousOn (fun z : E × Price n => W z.1 z.2) {z | Monotone z.2} := by
  intro z hz
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R,hR,hx,hp⟩ : ∃ R : ℝ, 1 < R ∧ ‖z.1‖ < R ∧ ‖z.2‖ < R := by
    obtain ⟨R,hR⟩ := exists_gt (max 1 (max ‖z.1‖ ‖z.2‖))
    exact ⟨R,by simpa using hR⟩
  obtain ⟨U,hu⟩ := h R hR (ε/3) (by positivity)
  obtain ⟨K,hk⟩ := hu.lip
  obtain ⟨τ,hτ,ap⟩ := (hk.and hu.approx).exists
  have hk' : Continuous (fun w : E × Price n => K * (‖w.1 - z.1‖ + ‖w.2 - z.2‖)) := by
    fun_prop
  have hk'' : K * (‖z.1 - z.1‖ + ‖z.2 - z.2‖) < ε/3 := by simpa using hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuous_fst.norm.tendsto z).eventually (gt_mem_nhds hx)),
    mem_nhdsWithin_of_mem_nhds ((continuous_snd.norm.tendsto z).eventually (gt_mem_nhds hp)),
    mem_nhdsWithin_of_mem_nhds ((hk'.tendsto z).eventually (gt_mem_nhds hk''))]
    with w hw hw₁ hw₂ hw₃
  have hw1 : ‖w.1‖ ≤ R := le_of_lt hw₁
  have hw2 : Box R w.2 := ⟨hw,le_of_lt hw₂⟩
  have hz2 : Box R z.2 := ⟨hz,hp.le⟩
  have he := lt_of_le_of_lt (hτ _ _ _ _ hw1 hx.le hw2 hz2) hw₃
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [abs_le.mp (ap _ _ hw1 hw2), abs_le.mp (ap _ _ hx.le hz2),
    abs_lt.mp he]

end OAI.NumberTheory.Langlands.FundamentalCurve.Slide
