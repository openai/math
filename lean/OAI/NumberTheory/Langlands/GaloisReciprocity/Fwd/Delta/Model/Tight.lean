module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Credit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Probe.Reverse
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotScalar.Valid.Rank
import Mathlib.Tactic.LinearCombination

/-!
# Tightness by backfill

On the scalar tape, the probe slot has full capacity.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta

open ArithmeticIntersections

variable {R : Arith} [LengthComplete R.G] {L : ℝ}

/-- Intermediate inputs. -/
structure Model (q : Probe L) (P : PrimePlaces R) (U : Set Nat.Primes)
    (t : SlotScalar R L) : Prop where
  probe : q.Valid
  horizon : Horizon U
  credit : Credit q P U t.base
  tape : t.Valid P U
  cheap : t.ProbeCheap q

namespace Model

variable {q : Probe L} {P : PrimePlaces R} {U : Set Nat.Primes}
  {t : SlotScalar R L} (h : Model q P U t)

include h

/-- Obtain a good backfill sample from reverse lenses. -/
theorem backfill_sample {i : Probe.Index} {B : Box L} (hb : B.mass ≤ t.width)
    (hq : (q.high i).mass ≤ t.width)
    {z : ℝ} {s : Finset Nat.Primes} {d : Nat.Primes → ℝ}
    (hm : (∑ p ∈ s, d p) = z * q.beta i)
    (hs : ∀ p ∈ s, p ∈ U ∧ Lens p 1 B (q.high i) (d p)) :
    ∃ a : Sample t.base.Cut,
      a.Good ((q.schedule t.base).tariff i) ∧ z ≤ a.total ∧
      a.total * rk (t.slot B) ≤ a.overlap (t.highSlot q i) (t.slot B) := by
  have hs' : ∀ p ∈ s, p ∈ U ∧ 0 < d p :=
    fun p hp => ⟨(hs p hp).1, (hs p hp).2.pos⟩
  refine ⟨_, h.credit.samples i _ _ hs', ?_, ?_⟩
  · change z ≤ (∑ p ∈ s, d p) / q.beta i
    rw [hm, mul_div_cancel_right₀ _ (q.beta_pos i).ne']
  · rw [overlap_comm]
    refine (h.credit.strict _ _ _ hs' _ _ ?_).ge
    exact fun p hp => h.tape.lens (hs p hp).1 (abs_one) hb hq (hs p hp).2

/-- On each inner limit, fill all slots in a basis. -/
private theorem backfill_inner {k : ℕ} {z M : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (s : Finset (Box L))
    (hb : rk (s.sup t.slot) = rk (⊤ : t.base.Cut))
    (hr : (∑ B ∈ s, rk (t.slot B)) = rk (⊤ : t.base.Cut))
    (hM : 1 + s.card ≤ M / (q.ref k).mass)
    (hs : ∀ B ∈ s, ∀ᶠ n in atTop, ∃ a : Sample t.base.Cut,
      a.Good ((q.schedule t.base).tariff (k,n)) ∧ z ≤ a.total ∧
      a.total * rk (t.slot B) ≤ a.overlap (t.highSlot q (k,n)) (t.slot B))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in (q.innerU : Filter ℤ), z * rk (⊤ : t.base.Cut) - ε ≤
      (q.schedule t.base).paid (t.highSlot q) M (k,n) := by
  let rate := max 1 (M / (q.ref k).mass)
  have heq (n) : (q.schedule t.base).rate M (k,n) = rate := by
    change max 1 (M / (q.high (k,n)).mass) = _
    rw [q.mass_eq]
  have ht : Tendsto
      (fun n => ∑ B ∈ s, ((q.schedule t.base).tariff (k,n)).invoice rate (t.slot B))
      q.innerU (𝓝 (rk (⊤ : t.base.Cut))) := by
    rw [← hr]
    exact tendsto_finsetSum s fun B _ => h.credit.invoice k _ _ (le_max_left _ _)
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
    (eventually_all_finset s).mpr (fun B hB => h.probe.large (hs B hB))]
    with n hi hn
  rw [Schedule.paid, heq]
  have h₁ := Sample.backfill_many (h.credit.tariff (k,n)) s t.slot hz hz' hn
    (show 1 + s.card ≤ rate from hM.trans (le_max_right _ _))
  rw [hb, Finset.sum_sub_distrib, ← Finset.mul_sum, hr] at h₁
  linear_combination h₁ + hi.le

private theorem backfill {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    ∃ M : ℝ, z * rk (⊤ : t.base.Cut) ≤
      (q.schedule t.base).partialCap (t.highSlot q) M := by
  obtain ⟨M, -, hm⟩ := h.probe.reverse_pack h.horizon h.tape.width_pos hz hz'
  refine ⟨1 + M, le_of_forall_pos_le_add fun ε hε => sub_le_iff_le_add.mp ?_⟩
  refine ge_of_tendsto (h.credit.reg.tendsto_paid _ _) ?_
  change ∀ᶠ i in q.flt, _
  refine Probe.eventually ?_
  filter_upwards [hm,
    h.probe.ref_mass.eventually (gt_mem_nhds h.tape.width_pos),
    h.probe.ref_mass.eventually (gt_mem_nhds zero_lt_one)] with k hk hkfit hk1
  obtain ⟨s, hf, hr, hcard, hs⟩ := hk
  refine h.backfill_inner hz.le hz'.le s ?_ (h.tape.sum_rank hf hr) ?_ ?_ ε hε
  · rw [h.tape.family_top hf hr]
  · rw [le_div_iff₀ (q.ref k).mass_pos, add_mul, one_mul]
    exact add_le_add hk1.le hcard
  · intro B hB
    obtain ⟨hb, he⟩ := hs B hB
    filter_upwards [he] with n hn
    obtain ⟨s', d, hm', hs'⟩ := hn
    exact h.backfill_sample hb.le (by rw [q.mass_eq]; exact hkfit.le) hm' hs'


theorem tight : (q.schedule t.base).cap (t.highSlot q) = rk (⊤ : t.base.Cut) := by
  refine le_antisymm (h.credit.reg.cap_le_top _) ?_
  conv_lhs => rw [← one_mul (rk _)]
  refine le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Iio 1) (tendsto_id.mul_const _)) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
  obtain ⟨M, hm⟩ := h.backfill hz.1 hz.2
  exact hm.trans (h.credit.reg.partial_le_cap _ M)

end Model
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta
