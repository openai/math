module

public import OAI.NumberTheory.Langlands.FuelChain

/-!
# Horizontal cuts along split flags
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open MeasureTheory
variable {L : Type*} [CompleteLattice L] {n : ℕ}

structure Hinge (C : FlagChain L n) (u : Fin n → L) (p : L → Prop) (d : L → ℝ) :
    Prop extends GoodRaw p d where
  regular (k) : p (C.cut k)
  piece (i) : p (u i)
  inf_bot (i) : u i ⊓ C.lo i = ⊥
  hi (i) : C.hi i = u i ⊔ C.lo i
  add (i) : d (C.hi i) = d (u i) + d (C.lo i)

namespace Hinge
variable {C : FlagChain L n} {u} {p : L → Prop} {d : L → ℝ}
  (h : Hinge C u p d)
include h

lemma good (i) : GoodRaw (cellP p (C.le i)) (cellD d (C.le i)) :=
  C.goodRaw_cell h.toGoodRaw h.regular i

variable [Ranked L] [CutOK L]

lemma size (i) : C.mass i = rk (u i) := by
  have j := rk_sup_add_rk_inf (u i) (C.lo i)
  rw [h.inf_bot,rk_bot,add_zero] at j
  rw [FlagChain.mass,h.hi,j,add_sub_cancel_right]

lemma shift (a : ℝ) : Hinge C u p (fun x => d x + a * rk x) where
  toGoodRaw := h.toGoodRaw.shift _
  regular := h.regular
  piece := h.piece
  inf_bot := h.inf_bot
  hi := h.hi
  add i := by
    rw [h.add,← h.size]; unfold FlagChain.mass; ring

lemma project {i} (x : C.Cell i) (hx : p x.val) :
    ∃ y, y ≤ u i ∧ p y ∧ rk x = rk y ∧ cellD d (C.le i) x ≤ d y := by
  refine ⟨_, inf_le_left,h.inf (h.piece i) hx,?_⟩
  have e : u i ⊔ x.val = C.hi i :=
    (sup_le ((h.hi i).symm ▸ le_sup_left) x.upper).antisymm
      ((h.hi i).le.trans (sup_le_sup_left x.lower _))
  have j := rk_sup_add_rk_inf (u i) x.val
  rw [e,← h.size,FlagChain.mass] at j
  have k := h.supermod (h.piece i) hx
  rw [e,h.add] at k
  constructor
  · rw [RankIcc.rk_eq]; linarith
  · unfold cellD; linarith

private lemma floor_le (t) : (∑ i, rawProfit (cellP p (C.le i)) (cellD d (C.le i)) t) ≤
    rawProfit p d t := by
  let P (a) (x) := p x ∧ x ≤ a
  let f (a) := rawProfit (P a) d t
  have b (a x) (hx : P a x) : d x - t * rk x ≤ f a :=
    le_ciSup (f := fun x : Subtype (P a) => d x - t * rk x.val)
      ⟨rawProfit p d t,by rintro _ ⟨x,rfl⟩; exact h.net_le x.property.1 t⟩ ⟨x,hx⟩
  have ne (a) : Nonempty (Subtype (P a)) := ⟨⟨_,h.bot,bot_le⟩⟩

  calc
    _ ≤ ∑ i, (f (C.hi i) - f (C.lo i)) := by
      refine Finset.sum_le_sum fun i _ => (h.good i).profit_le fun x hx => ?_
      obtain ⟨y,le,hy,r,e⟩ := h.project x hx
      rw [r]
      refine le_sub_comm.mp ?_
      unfold f rawProfit
      refine ciSup_le ?_
      rintro ⟨z,hz,lez⟩
      have inf : y ⊓ z = ⊥ := le_bot_iff.mp ((inf_le_inf le lez).trans (h.inf_bot i).le)
      have j := h.supermod hy hz
      rw [inf,h.zero] at j
      have s := rk_sup_add_rk_inf y z
      rw [inf,rk_bot,add_zero] at s
      have a := b (C.hi i) _ ⟨h.sup hy hz,(sup_le_sup le lez).trans (h.hi i).ge⟩
      rw [s] at a
      change d z - t * rk z ≤ f (C.hi i) - _
      linarith
    _ ≤ _ := by
      rw [C.sum_sub]
      have bot := b ⊥ ⊥ ⟨h.bot,le_rfl⟩
      rw [h.zero,rk_bot,mul_zero,sub_zero] at bot
      refine (sub_le_self _ bot).trans ?_
      exact ciSup_le (fun x => h.net_le x.property.1 t)

lemma kernel (t) : fuelKernel p d t =
    ∑ i, fuelKernel (cellP p (C.le i)) (cellD d (C.le i)) t := by
  unfold fuelKernel
  rw [Finset.sum_sub_distrib,← (C.rawProfit_le_sum h.toGoodRaw h.regular t).antisymm (h.floor_le t)]
  split
  · simp only [cellD,RankIcc.val_top,C.rk_top_cell,Finset.sum_sub_distrib,
      ← Finset.mul_sum,C.sum_mass]
    rw [← Finset.sum_sub_distrib,C.sum_sub,h.zero,sub_zero]
  · simp

lemma fuel_eq : fuel p d = C.chainFuel p d := by
  rw [C.chainFuel_eq]
  simp only [fuel,h.kernel,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => (h.good i).kernel_nonneg _)]
  rw [lintegral_finsetSum,Finset.mul_sum]
  exact fun i _ => (h.good i).measurable_kernel.ennreal_ofReal

end Hinge

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
