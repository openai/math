module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Tariff
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.LinearCombination


/-!
# Capacity of a regular schedule

Take asymptotic capacity. Prove polymatroid properties and
the basic information inequalities.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta

/-- Ultralimit for eventually bounded real quantities. -/
theorem bounded_ultralimit {ι : Type*} {u : Ultrafilter ι} {f : ι → ℝ} {a b : ℝ}
    (h : ∀ᶠ i in (u : Filter ι), a ≤ f i ∧ f i ≤ b) :
    Tendsto f (u : Filter ι) (𝓝 (limUnder (u : Filter ι) f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds
    (u.map f) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨x, hx⟩

namespace Schedule

variable {ι L : Type*}

theorem one_le_rate (s : Schedule ι L) (M : ℝ) (i : ι) : 1 ≤ s.rate M i := le_max_left ..

theorem rate_nonneg (s : Schedule ι L) (M : ℝ) (i : ι) : 0 ≤ s.rate M i :=
  zero_le_one.trans (s.one_le_rate M i)

theorem rate_mul {s : Schedule ι L} {i : ι} (hi : 0 < s.mass i) (M : ℝ) :
    s.rate M i * s.mass i = max (s.mass i) M := by
  rw [rate, max_mul_of_nonneg _ _ hi.le, one_mul, div_mul_cancel₀ _ hi.ne']

variable [CompleteLattice L] [Ranked L]

def partialCap (s : Schedule ι L) (x : ι → L) (M : ℝ) : ℝ :=
  limUnder (s.ultra : Filter ι) (s.paid x M)

/-- Basic assumptions: eventually regular tariffs, probe mass in
`(0,1]`, and cheapness for constant sequences. -/
structure Regular (s : Schedule ι L) : Prop where
  reg : ∀ᶠ i in (s.ultra : Filter ι), (s.tariff i).Regular
  mass : ∀ᶠ i in (s.ultra : Filter ι), 0 < s.mass i ∧ s.mass i ≤ 1
  low (v : L) : s.Cheap (fun _ => v) (rk v)

namespace Regular

variable {s : Schedule ι L} (hs : s.Regular)
include hs

theorem tendsto_paid (x : ι → L) (M : ℝ) :
    Tendsto (s.paid x M) (s.ultra : Filter ι) (𝓝 (s.partialCap x M)) := by
  refine bounded_ultralimit (a := rk (⊥ : L)) (b := rk (⊤ : L)) ?_
  filter_upwards [hs.reg] with i hi
  exact ⟨(rk_mono bot_le).trans (hi.rk_le_pay (s.one_le_rate M i) _),
    hi.pay_le_top (s.rate_nonneg M i) _⟩

theorem partial_le_top (x : ι → L) (M : ℝ) : s.partialCap x M ≤ rk (⊤ : L) := by
  refine le_of_tendsto (hs.tendsto_paid x M) ?_
  filter_upwards [hs.reg] with i hi
  exact hi.pay_le_top (s.rate_nonneg M i) _

theorem bdd_partial (x : ι → L) : BddAbove (Set.range (s.partialCap x)) :=
  ⟨_, Set.forall_mem_range.mpr (hs.partial_le_top x)⟩

theorem partial_mono {x y : ι → L} {M N : ℝ}
    (hx : ∀ᶠ i in (s.ultra : Filter ι), x i ≤ y i) (hm : M ≤ N) :
    s.partialCap x M ≤ s.partialCap y N := by
  refine le_of_tendsto_of_tendsto (hs.tendsto_paid x M) (hs.tendsto_paid y N) ?_
  filter_upwards [hs.reg, hs.mass, hx] with i hi hw hxy
  have hr : s.rate M i ≤ s.rate N i :=
    max_le_max le_rfl (div_le_div_of_nonneg_right hm hw.1.le)
  exact hi.pay_mono (s.rate_nonneg M i) hr hxy

theorem partial_le_cap (x : ι → L) (M : ℝ) : s.partialCap x M ≤ s.cap x :=
  le_ciSup (hs.bdd_partial x) M

theorem tendsto_partial (x : ι → L) :
    Tendsto (s.partialCap x) atTop (𝓝 (s.cap x)) :=
  tendsto_atTop_ciSup (fun _ _ h => hs.partial_mono (.of_forall fun _ => le_rfl) h)
    (hs.bdd_partial x)

theorem cap_le_top (x : ι → L) : s.cap x ≤ rk (⊤ : L) :=
  ciSup_le (hs.partial_le_top x)

theorem cap_mono {x y : ι → L} (hx : ∀ᶠ i in (s.ultra : Filter ι), x i ≤ y i) :
    s.cap x ≤ s.cap y :=
  ciSup_le fun M => (hs.partial_mono hx le_rfl).trans (hs.partial_le_cap y M)

theorem cap_submod (x y : ι → L) :
    s.cap (fun i => x i ⊔ y i) + s.cap (fun i => x i ⊓ y i) ≤ s.cap x + s.cap y := by
  refine le_of_tendsto_of_tendsto'
    ((hs.tendsto_partial _).add (hs.tendsto_partial _))
    ((hs.tendsto_partial x).add (hs.tendsto_partial y)) (fun M => ?_)
  refine le_of_tendsto_of_tendsto
    ((hs.tendsto_paid _ M).add (hs.tendsto_paid _ M))
    ((hs.tendsto_paid x M).add (hs.tendsto_paid y M)) ?_
  filter_upwards [hs.reg] with i hi
  exact hi.pay_sup_add_pay_inf (s.rate_nonneg M i) _ _

theorem invoice_bound {x : ι → L} {b : ℝ} (hx : s.Cheap x b) (M : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (s.ultra : Filter ι),
      (s.tariff i).invoice (s.rate M i) (x i) ≤ b + ε := by
  have hM : 0 < 1 + max 1 M := add_pos zero_lt_one (lt_of_lt_of_le zero_lt_one (le_max_left ..))
  let δ := ε / (1 + max 1 M)
  have hδ : 0 < δ := div_pos hε hM
  filter_upwards [hs.reg, hs.mass, hx δ hδ] with i hi hw h
  obtain ⟨y, hy, hd, hp⟩ := h
  refine (hi.invoice_le (s.rate_nonneg M i) _ hy).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left hd (s.rate_nonneg M i)
  rw [mul_left_comm _ δ, rate_mul hw.1] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (max_le_max hw.2 (le_refl M)) hδ.le
  have h₃ : δ * (1 + max 1 M) = ε := div_mul_cancel₀ _ hM.ne'
  linear_combination hp + h₁ + h₂ + h₃

theorem cap_le {x : ι → L} {b : ℝ} (hx : s.Cheap x b) : s.cap x ≤ b := by
  refine ciSup_le (f := s.partialCap x) fun M => ?_
  refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hs.tendsto_paid x M) ?_
  filter_upwards [hs.reg, hs.invoice_bound hx M hε] with i hi h
  exact (hi.pay_le_invoice (s.rate_nonneg M i) _).trans h

theorem cap_const (v : L) : s.cap (fun _ => v) = rk v := by
  refine le_antisymm (hs.cap_le (hs.low v)) (le_trans ?_ (hs.partial_le_cap _ 0))
  refine ge_of_tendsto (hs.tendsto_paid _ _) ?_
  filter_upwards [hs.reg] with i hi
  exact hi.rk_le_pay (s.one_le_rate _ i) v

end Regular
end Schedule
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta
