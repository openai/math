module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Schedule.Regular.Information
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Capacity on projections

Paying respects quotients which are strict for the prices.
This yields a restriction principle for the information.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta

variable {L K : Type*} [CompleteLattice L] [CompleteLattice K]
  [Ranked L] [Ranked K]
  {p : L → K} {q : K → L}

/-- Projection `p`, pullback `q`: rank-preserving quotient. -/
structure Projection (p : L → K) (q : K → L) : Prop where
  onto (v) : p (q v) = v
  pull (v x) : q (v ⊔ p x) = q v ⊔ x
  rank (v) : rk (q v) = rk (q ⊥) + rk v

/-- Price condition on projection: net expense contracts in both directions. -/
structure Respects (p : L → K) (q : K → L) (c : Tariff L) (d : Tariff K) : Prop where
  push (x) (hx : c.adm x) : d.adm (p x) ∧ d.price (p x) - rk (p x) ≤ c.price x - rk x
  pull (v) (hv : d.adm v) : c.adm (q v) ∧ c.price (q v) - rk (q v) ≤ d.price v - rk v

namespace Projection

variable (hp : Projection p q)
include hp

theorem pull_push (x) : q (p x) = q ⊥ ⊔ x := by
  simpa only [bot_sup_eq] using hp.pull ⊥ x

theorem gap_pull (v x) :
    gap (q v) x = gap v (p x) + (rk (q ⊥) + rk (p x) - rk x) := by
  rw [gap_eq, ← hp.pull, hp.rank, gap_eq]
  abel

theorem pay {c : Tariff L} {d : Tariff K} (hc : c.Regular) (hd : d.Regular)
    (hr : Respects p q c d) {t : ℝ} (ht : 1 ≤ t) (v : K) :
    c.pay t (q v) = rk (q ⊥) + d.pay t v := by
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  apply le_antisymm
  · refine hd.le_add_pay fun w hw => ?_
    obtain ⟨hy, hy'⟩ := hr.pull w hw
    refine (hc.pay_le ht₀ _ hy).trans ?_
    rw [hp.rank] at hy'
    rw [hp.gap_pull, hp.onto, hp.rank w, sub_self, add_zero]
    linear_combination hy'
  · refine hc.le_pay fun x hx => ?_
    obtain ⟨hy, hy'⟩ := hr.push x hx
    have h : 0 ≤ rk (q ⊥) + rk (p x) - rk x := by
      rw [← hp.rank, hp.pull_push]
      exact sub_nonneg.mpr (rk_mono le_sup_right)
    rw [hp.gap_pull]
    linear_combination hd.pay_le ht₀ v hy + hy' + mul_le_mul_of_nonneg_right ht h


end Projection

variable {ι : Type*}

/-- Compatible regular schedules under projection. -/
structure Projects (p : L → K) (q : K → L) (s : Schedule ι L) (t : Schedule ι K) : Prop
    extends Projection p q where
  source : s.Regular
  target : t.Regular
  ultra : s.ultra = t.ultra
  mass : s.mass = t.mass
  respects : ∀ᶠ i in (s.ultra : Filter ι), Respects p q (s.tariff i) (t.tariff i)

namespace Projects

variable {s : Schedule ι L} {t : Schedule ι K} (hp : Projects p q s t)
include hp

theorem cap (v : ι → K) : s.cap (fun i => q (v i)) = rk (q ⊥) + t.cap v := by
  have h (M : ℝ) : s.partialCap (fun i => q (v i)) M = rk (q ⊥) + t.partialCap v M := by
    refine tendsto_nhds_unique (hp.source.tendsto_paid _ M) ?_
    rw [hp.ultra]
    refine ((hp.target.tendsto_paid v M).const_add (rk (q ⊥))).congr' ?_
    filter_upwards [hp.ultra ▸ hp.source.reg, hp.target.reg, hp.ultra ▸ hp.respects]
      with i hs ht hr
    dsimp only [Schedule.paid]
    rw [hp.toProjection.pay hs ht hr (s.one_le_rate M i)]
    simp only [Schedule.rate, hp.mass]
  exact tendsto_nhds_unique (hp.source.tendsto_partial _)
    (((hp.target.tendsto_partial v).const_add (rk (q ⊥))).congr fun M => (h M).symm)


theorem delta (x : ι → L) (v : K) :
    s.delta x (q v) =
      t.delta (fun i => p (x i)) v + s.cap x - t.cap (fun i => p (x i)) := by
  have h : (fun i => x i ⊔ q v) = fun i => q (p (x i) ⊔ v) := by
    funext i
    rw [sup_comm (p (x i)), hp.pull, sup_comm]
  unfold Schedule.delta
  rw [h, hp.cap, hp.rank v]
  abel

variable [CutOK L] [CutOK K]

/-- If information agrees for `w` and its projection (same rank), it
agrees for every `v ≤ w` too. Here tests match eventually. -/
theorem delta_restrict {x : ι → L} {y : ι → K}
    (hxy : ∀ᶠ i in (t.ultra : Filter ι), p (x i) = y i)
    {v w : L} (hvw : v ≤ w) (hr : rk (p w) = rk w)
    (hw : s.delta x w = t.delta y (p w)) :
    s.delta x v = t.delta y (p v) := by
  have hs := hp.source.delta_gain x
  have ht := hp.target.delta_gain y
  have d (u : K) := hp.delta x u
  simp only [hp.target.delta_congr (x := fun i => p (x i)) hxy] at d
  have hd : w ⊓ q ⊥ = ⊥ := by
    have h := rk_sup_add_rk_inf (q ⊥) w
    rw [← hp.toProjection.pull_push w, hp.rank (p w), hr, inf_comm] at h
    refine (eq_of_le_of_rk_ge bot_le ?_).symm
    rw [rk_bot]
    linear_combination h
  have split : Split (s.delta x) (q ⊥) w := by
    rw [Split, ← hp.toProjection.pull_push, d (p w), hw, d ⊥, ht.bot]
    abel
  have split' := hs.split_mono (disjoint_iff.mpr hd).symm split le_rfl hvw
  rw [Split, ← hp.toProjection.pull_push, d (p v), d ⊥, ht.bot] at split'
  linear_combination -split'

end Projects
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta
