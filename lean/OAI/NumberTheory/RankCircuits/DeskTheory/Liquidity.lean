module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Factory

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}
variable {T U : Config S K α}


def up (x : Reel C Ω α) (v : Flavor K) (T : Config S K α) :=
  x.price v T - x.price v 0

@[simp] lemma up_zero (v : Flavor K) : x.up v 0 = 0 := sub_self _

lemma Roll.up_cold (hx : x.Roll) (T : Config S K α) : x.up .cold T = x.price .cold T := by
  rw [up,hx.cold_zero,sub_zero]

lemma Iso.up {e E} (i : x.Iso y e E) (hy : y.Roll) (v : Flavor K)
    {T : Config S K β} (hT : T.Good) : x.up v (pull e T) = y.up v T := by
  have h := i.price hy v good_zero
  rw [map_zero] at h
  unfold Reel.up; rw [h,i.price hy v hT]

/-- Negative offset from finite places. -/
def localSum (x : Reel C Ω α) :=
  x.pot 0 - wt K * (∑ w, x.price (.arch w) 0)

lemma Roll.local_tendsto (hx : x.Roll) :
    Tendsto (fun s => wt K * ∑ v ∈ s, x.price (.fin v) 0) atTop (𝓝 x.localSum) := by
  refine ((hx.tendsto_pot good_zero).sub_const _).congr ?_
  intro s
  simp [flux, profile, hx.cold_zero, mul_add]

lemma Roll.local_nonpos (hx : x.Roll) : x.localSum ≤ 0 := by
  refine le_of_tendsto hx.local_tendsto (Eventually.of_forall fun _ => ?_)
  exact mul_nonpos_of_nonneg_of_nonpos weight_nonneg (Finset.sum_nonpos
    (fun v _ => (hx.fin_le v good_zero).trans hx.cold_zero.le))

lemma Roll.local_rebate (hx : x.Roll) (hy : y.Roll)
    (h : ∀ v, y.price (.fin v) 0 ≤ x.price (.fin v) 0)
    (s : Finset (FinPlace K)) (r : FinPlace K → ℝ)
    (hr : ∀ v ∈ s, y.price (.fin v) 0 + r v ≤ x.price (.fin v) 0) :
    y.localSum + wt K * (∑ v ∈ s, r v) ≤ x.localSum := by
  rw [add_comm, ← le_sub_iff_add_le]
  apply ge_of_tendsto (hx.local_tendsto.sub hy.local_tendsto)
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ weight_nonneg
  exact (Finset.sum_le_sum (fun v hv => le_sub_iff_add_le'.mpr (hr v hv))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ht (fun v _ _ => sub_nonneg.mpr (h v)))

lemma Roll.local_mono (hx : x.Roll) (hy : y.Roll)
    (h : ∀ v, y.price (.fin v) 0 ≤ x.price (.fin v) 0) : y.localSum ≤ x.localSum := by
  simpa using hx.local_rebate hy h ∅ 0 (by simp)

namespace Ready

variable {t u : Arch K → Config S K α}

def liquid (hx : x.Ready) (t : Arch K → Config S K α) :=
  hx.ht + wt K * ∑ w, x.up (.arch w) (t w)

lemma liquid_eq (hx : x.Ready) (t : Arch K → Config S K α) :
    hx.liquid t = x.localSum - hx.cap + wt K * ∑ w, x.price (.arch w) (t w) := by
  unfold liquid ht localSum up
  rw [Finset.sum_sub_distrib]; ring

lemma liquid_zero (hx : x.Ready) : hx.liquid 0 = hx.ht := by simp [liquid]

lemma liquid_bound (hx : x.Ready) (b : Arch K → ℝ)
    (h : ∀ w, x.price (.arch w) (t w) ≤ b w) :
    hx.liquid t ≤ wt K * ∑ w, b w := by
  rw [liquid_eq]
  exact (add_le_of_nonpos_left (sub_nonpos.mpr (hx.roll.local_nonpos.trans hx.cap_nonneg))).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => h w)) weight_nonneg)

lemma liquid_compare (hx : x.Ready) (hy : y.Ready)
    {u : Arch K → Config S K β}
    (hc : hx.cap ≤ hy.cap)
    (h : ∀ v, y.price (.fin v) 0 ≤ x.price (.fin v) 0)
    (a : ∀ w, y.price (.arch w) (u w) ≤ x.price (.arch w) (t w)) :
    hy.liquid u ≤ hx.liquid t := by
  rw [liquid_eq, liquid_eq]
  exact add_le_add (sub_le_sub (hx.roll.local_mono hy.roll h) hc)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => a w)) weight_nonneg)

lemma liquid_mono (hx : x.Ready)
    (h : ∀ w, x.price (.arch w) (t w) ≤ x.price (.arch w) (u w)) :
    hx.liquid t ≤ hx.liquid u :=
  hx.liquid_compare hx le_rfl (fun _ => le_rfl) h

lemma liquid_iso (hx : x.Ready) (hy : y.Ready) {e E} (i : x.Iso y e E)
    {t : Arch K → Config S K β} (ht : ∀ w, (t w).Good) :
    hx.liquid (fun w => pull e (t w)) = hy.liquid t := by
  unfold liquid
  simp only [hx.ht_iso hy i, i.up hy.roll _ (ht _)]

lemma liquid_pi {I : Type} [Fintype I] {Ω α : I → Type}
    [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {x : ∀ i, Reel C (Ω i) (α i)} (hx : ∀ i, (x i).Ready)
    {t : ∀ i, Arch K → Config S K (α i)} (ht : ∀ i w, (t i w).Good) :
    (Ready.pi hx).liquid (fun w => ∑ i, pull (proj i) (t i w)) ≤
      ∑ i, (hx i).liquid (t i) := by
  unfold liquid
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset I))]
  refine add_le_add (ht_pi hx) ?_
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl (fun w _ => ?_)
  unfold up
  rw [price_pi (fun i => (hx i).roll) _ (fun i => ht i w),
      base_pi (fun i => (hx i).roll), Finset.sum_sub_distrib]

lemma liquid_rebate (hx : x.Ready) (hy : y.Ready) {u : Arch K → Config S K β}
    (h : ∀ v, y.price (.fin v) 0 ≤ x.price (.fin v) 0)
    (s : Finset (FinPlace K)) (r : FinPlace K → ℝ) (d : Arch K → ℝ)
    (hr : ∀ v ∈ s, y.price (.fin v) 0 + r v ≤ x.price (.fin v) 0)
    (hd : ∀ w, y.price (.arch w) (u w) + d w ≤ x.price (.arch w) (t w)) :
    hy.liquid u + (hy.cap - hx.cap) +
      wt K * (∑ v ∈ s, r v) + wt K * ∑ w, d w ≤ hx.liquid t := by
  rw [liquid_eq, liquid_eq]
  calc
    _ = (y.localSum + wt K * ∑ v ∈ s, r v) - hx.cap +
        wt K * ∑ w, (y.price (.arch w) (u w) + d w) := by
      rw [Finset.sum_add_distrib]; ring
    _ ≤ _ :=
      add_le_add (sub_le_sub (hx.roll.local_rebate hy.roll h s r hr) le_rfl)
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hd w)) weight_nonneg)

lemma kernel_rebate (hx : x.Ready) (f : α → β) (ht : ∀ w, (t w).Good)
    (d : Arch K → ℝ) (hd : ∀ w, 0 ≤ d w)
    (s : Finset (FinPlace K)) (a : FinPlace K → ℝ) (ha : ∀ v ∈ s, 0 ≤ a v) :
    (hx.residual f).liquid t + hx.rate f +
      (∑ v ∈ s, wt K * (a v * x.H f - x.up (.fin v) (send (a v) f))) +
      wt K * (∑ w, d w * x.H f) ≤ hx.liquid (fun w => t w + send (d w) f) := by
  rw [← Finset.mul_sum]
  apply hx.liquid_rebate (hx.residual f)
    (fun v => hx.residual_price (.fin v) f good_zero)
  · intro v hv
    have h := hx.residual_bound (.fin v) f good_zero (ha v hv)
    rw [add_zero] at h
    unfold up
    linarith only [h]
  · intro w
    rw [add_comm (t w)]
    exact le_sub_iff_add_le.mp (hx.residual_bound _ f (ht w) (hd w))

end Ready
end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
