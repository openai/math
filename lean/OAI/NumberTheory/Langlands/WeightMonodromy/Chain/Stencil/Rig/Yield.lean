module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stencil.Rig.Occupancy

/-!
# Yield of the poly trade
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

open Filter Topology Tensor Tensor.Penalty

namespace Stencil

variable {J : Job} (P : Stencil J)

variable {P}

namespace Rig

variable (g : Rig P)
variable {s : Spot} {b : ℝ}


def claim :=
  g.scale^2 / g.σ * ((1-100*J.ε) * (area * J.area))

structure Rich (C b : ℝ) : Prop where
  fullL : g.Full J.left b
  fullR : g.Full J.right b
  high : g.claim + g.shortfall ≤ g.harvest b - g.penalty C b J.left - g.penalty C b J.right

lemma penalty_vanish (C s) :
    Tendsto (fun b => g.penalty C b s) atTop (𝓝 0) := by
  have h := tendsto_const_nhds.div_atTop
    (a := Fintype.card (g.Leg s) * (C * Real.sqrt (g.bound s))) Real.tendsto_sqrt_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with b hb
  rw [penalty,Real.sqrt_mul' _ hb.le]
  field_simp
  rw [Real.sq_sqrt hb.le]

private lemma slack :
    (1-100*J.ε) + (1+2*J.ε)^2 < (1-2*J.ε)*(1-J.ε)^3 * (2*(1-J.ε)) := by
  have lo : 1 - 4*J.ε ≤ (1-J.ε)^4 := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -J.ε) (by linarith [J.tiny]) 4
  linarith only [mul_le_mul_of_nonneg_left lo (by linarith [J.tiny] : 0 ≤ 1-2*J.ε),
    J.εpos,sq_nonneg J.ε]


lemma often_high (C) :
    ∀ᶠ b in atTop, g.claim + g.shortfall ≤ g.harvest b - g.penalty C b J.left - g.penalty C b J.right := by
  let top := g.scale^2 / g.σ * ((1-2*J.ε)*(1-J.ε)^3 * ∑ l, P.quota l)
  have big : g.claim + g.shortfall < top - 0 - 0 - 0 := by
    rw [sub_zero,sub_zero,sub_zero,claim, shortfall, ← mul_add,← add_mul]
    refine mul_lt_mul_of_pos_left ?_ (div_pos (pow_pos g.scale_pos _) g.gap)
    apply (mul_lt_mul_of_pos_right slack (mul_pos area_pos J.area_pos)).trans_le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left P.quota_sum
      (mul_nonneg (by linarith [J.tiny]) (pow_nonneg (by linarith [J.tiny]) _))
  have van : Tendsto (fun b => ∑ l, g.reward b l * 3) atTop (𝓝 0) := by
    simp only [reward, div_mul_eq_mul_div,← Finset.sum_div]
    exact tendsto_const_nhds.div_atTop tendsto_id
  exact ((((tendsto_const_nhds.sub van).sub (g.penalty_vanish C J.left)).sub
    (g.penalty_vanish C J.right)).eventually (le_mem_nhds big))


variable [BetaAPI]

lemma often_rich {ι : Type*} {G : ι → Rig P} {F : Filter ι}
    (hG : Tendsto (fun i => (G i).ratio) F atTop) (C) :
    ∀ᶠ i in F, ∀ᶠ b in atTop, (G i).Rich C b := by
  filter_upwards [often_full hG J.leaf_left, often_full hG J.leaf_right] with i hl hr
  filter_upwards [hl,hr,(G i).often_high C] with b hl hr h
  exact ⟨hl,hr,h⟩


variable {K : Type} [Field K] [SheetAPI] [ScalarAPI] [Amplify.API]
  {p : Price Space K} {τ : Tariff K} (hp : p.MetricLaw τ) (hsd : τ.side = 0)
  (hb : 0 < b) {C : ℝ} (hC : 0 ≤ C) (loss : Loss τ (C/b)) (hr : g.Rich C b)

include hp hsd hb hC loss hr

lemma wins :
    ↑(g.ordinaryReal b J.left + g.ordinaryReal b J.right + g.claim + g.shortfall) ≤
      g.winsL b p + g.winsR b p := by
  obtain ⟨l,hl,wl⟩ := g.amplify hp hsd hb J.leaf_left hr.fullL hC loss _ (g.slowL hb)
  obtain ⟨r,hrr,wr⟩ := g.amplify hp hsd hb J.leaf_right hr.fullR hC loss _ (g.slowR hb)
  apply le_trans _ (add_le_add wl wr)
  rw [← EReal.coe_add,EReal.coe_le_coe_iff]
  linarith only [hr.high,g.gain hb hl hrr]


variable {A : Type} [CommRing A] [Algebra K A]

/-- Exchange. If we can start in the extended experiment at `u`
and reach an experiment at `v` (plus bonus coupons) with price
increase at most `pay` plus installation shortfall; and if the
increase `pay` is accounted exactly by the projection of `v`;
then we gain our claim. -/
lemma exchange (w : Back Space K A) (u : Sheet Space A) (v : Sheet Space (Arena A))
    (base : EReal) (pay : ℝ)
    (finalize : base + pay ≤ p.cost (w.applyTo (v.map (Arena.proj K))))
    (path : p.cost ((g.roots b w).applyTo (v * (g.books b * g.loot b))) ≤
      p.cost ((g.roots b w).applyTo (u.map (Arena.embed K) * g.books b)) +
        ↑(pay + g.shortfall)) :
    base + g.claim ≤ p.cost (w.applyTo u) := by
  have h := add_le_add finalize (g.wins hp hsd hb hC loss hr)
  rw [← add_assoc (p.cost _)] at h
  have h := (h.trans (g.close_cost hp.toLaw.sheet hb w v)).trans path
  rw [g.open_cost b hp.toLaw.sheet, g.ordinary_eq hp hsd hb J.leaf_left.toFit,
    g.ordinary_eq hp hsd hb J.leaf_right.toFit] at h
  rw [← (EReal.addLECancellable_coe
    (g.ordinaryReal b J.left + g.ordinaryReal b J.right + (pay + g.shortfall))).add_le_add_iff_right]
  simp only [EReal.coe_add] at h ⊢
  convert h using 1 <;> ac_rfl

end Rig
end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
