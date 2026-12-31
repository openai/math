module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Schedule
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Sample
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Asymptotic payment

With probe meeting tightness, information bounds sampled overlap.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Schedule.Regular

variable {ι L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {s : Schedule ι L}

/-- Given a tight probe `h`, finite horizon samples, test `x` inside
`h`, and a fixed low cut `v` eventually disjoint from `h`:
the asymptotic sampled overlap is paid by information. -/
theorem payment (hs : s.Regular)
    (a : ι → Sample L) (ha : ∀ᶠ i in (s.ultra : Filter ι), (a i).Good (s.tariff i))
    {C : ℝ} (hC : ∀ᶠ i in (s.ultra : Filter ι), (a i).total * s.mass i ≤ C)
    {h x : ι → L} (hh : s.Cheap h (s.cap h)) {v : L}
    (hx : ∀ᶠ i in (s.ultra : Filter ι), x i ≤ h i)
    (hv : ∀ᶠ i in (s.ultra : Filter ι), h i ⊓ v = ⊥)
    {j : ℝ} (hj : Tendsto (fun i => (a i).overlap (x i) v) (s.ultra : Filter ι) (𝓝 j)) :
    j ≤ s.delta x v := by
  let y := fun i => x i ⊔ v
  suffices j + s.cap y + s.cap h ≤ s.cap x + rk v + s.cap h by
    unfold delta
    linear_combination this
  refine le_of_tendsto (((hs.tendsto_partial y).const_add j).add (hs.tendsto_partial h))
    (.of_forall fun M => ?_)
  let N := max 1 M + C
  change j + s.partialCap y M + s.partialCap h M ≤ _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h₀ := hs.partial_le_cap x N
  suffices j + s.partialCap y M + s.partialCap h M ≤
      s.partialCap x N + (rk v + ε / 2) + (s.cap h + ε / 2) by
    linear_combination this + h₀
  refine le_of_tendsto_of_tendsto
    ((hj.add (hs.tendsto_paid y M)).add (hs.tendsto_paid h M))
    (((hs.tendsto_paid x N).add_const _).add_const _) ?_
  filter_upwards [hs.reg, hs.mass, ha, hC, hx, hv,
    hs.invoice_bound hh N (half_pos hε),
    hs.invoice_bound (hs.low v) N (half_pos hε)] with i hi hw hg hc hxi hvi ih iv
  have ht := s.rate_nonneg M i
  have ht' := add_nonneg ht hg.nonneg
  have hr : s.rate M i + (a i).total ≤ s.rate N i := by
    apply le_of_mul_le_mul_right _ hw.1
    rw [add_mul, rate_mul hw.1, rate_mul hw.1]
    exact (add_le_add (max_le_max hw.2 (le_refl M)) hc).trans (le_max_right _ N)
  exact (hg.payment hi ht hxi hvi).trans <|
    add_le_add (add_le_add (hi.pay_mono ht' hr le_rfl)
      ((hi.invoice_mono ht' hr _).trans iv))
      ((hi.invoice_mono ht' hr _).trans ih)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Schedule.Regular
