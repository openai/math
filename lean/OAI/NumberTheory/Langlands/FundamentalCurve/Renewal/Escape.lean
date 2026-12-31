module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-!
# Positive escape and truncation

For one-interval renewal. A sequence of bundles on an ultrafilter has
uniformly integrable negative tails, bounded rank and mean absolute slope,
but might have positive escape. This quantity is monotone under maps that
increase upper deviations (allowing threshold shifts).

Truncating away the high slopes at a fresh, independent threshold
produces UI bundles, with rank asymptotically unchanged and degree
loss equal to the escape.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections Filter Topology
open scoped Ac

variable {I : Type} (U : UFrame I) {R : Arith}

/-- Uniform integrability except for the upper tail. -/
structure OneSided (A : I → R.Bundle) : Prop where
  rank : ∃ c : ℝ, ∀ᶠ i in U.f, (A i).rank ≤ c
  bound : ∃ b : ℝ, ∀ᶠ i in U.f, (A i).dPlus 0 ≤ b
  lower (ε : ℝ) : 0 < ε → ∃ t, ∀ᶠ i in U.f, (A i).dNeg t ≤ ε

def escape (A : I → R.Bundle) : ℝ :=
  sInf {b | ∃ t, ∀ᶠ i in U.f, (A i).dPlus t ≤ b}

namespace OneSided

variable {U} {A B : I → R.Bundle}

theorem upper (h : OneSided U A) {b : ℝ} (hb : escape U A < b) :
    ∃ t, ∀ᶠ i in U.f, (A i).dPlus t ≤ b := by
  obtain ⟨c,hc⟩ := h.bound
  obtain ⟨d,⟨t,ht⟩,hd⟩ := exists_lt_of_csInf_lt (by exact ⟨c, 0, hc⟩) hb
  exact ⟨t,ht.mono fun _ he => he.trans hd.le⟩

variable [R.Coherent]

theorem escape_nonneg (h : OneSided U A) : 0 ≤ escape U A := by
  obtain ⟨c,hc⟩ := h.bound
  refine le_csInf ⟨c,0,hc⟩ ?_
  rintro b ⟨t,ht⟩
  obtain ⟨i,hi⟩ := ht.exists
  exact ((A i).dPlus_nonneg _).trans hi

theorem escape_le {t b : ℝ} (h : ∀ᶠ i in U.f, (A i).dPlus t ≤ b) :
    escape U A ≤ b := by
  refine csInf_le ⟨0, ?_⟩ ⟨t,h⟩
  rintro _ ⟨s,hs⟩
  obtain ⟨i,hi⟩ := hs.exists
  exact ((A i).dPlus_nonneg _).trans hi

theorem eventually_lt (t : ℝ) {b : ℝ} (hb : b < escape U A) :
    ∀ᶠ i in U.f, b < (A i).dPlus t := by
  simp_rw [← not_le]
  exact Ultrafilter.eventually_not.mpr fun h => hb.not_ge (escape_le h)

theorem escape_mono (hb : OneSided U B)
    (h : ∀ t, ∃ s, ∀ᶠ i in U.f, (A i).dPlus s ≤ (B i).dPlus t) :
    escape U A ≤ escape U B := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hlt
  obtain ⟨t,ht⟩ := hb.upper hlt
  obtain ⟨s,hs⟩ := h t
  exact escape_le ((hs.and ht).mono fun _ p => p.1.trans p.2)

private theorem uiMk
    (hr : ∃ c : ℝ, ∀ᶠ i in U.f, (A i).rank ≤ c)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in U.f, (A i).dPlus t ≤ ε)
    (hn : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in U.f, (A i).dNeg t ≤ ε) :
    Arith.UI U A := by
  refine ⟨hr,?_,?_⟩
  · simp only [Arith.Bundle.tiltSup_nil, EReal.coe_le_coe_iff]
    exact hp
  · intro ε he
    obtain ⟨t,ht⟩ := hn ε he
    refine ⟨-t, ?_⟩
    filter_upwards [ht] with i hi
    rw [Arith.Bundle.dNeg] at hi
    rw [neg_neg, Arith.Bundle.tiltSup_nil, EReal.coe_le_coe_iff]
    linarith

theorem ui (h : OneSided U A) (he : escape U A ≤ 0) : Arith.UI U A :=
  uiMk h.rank (fun _ hε => h.upper (lt_of_le_of_lt he hε)) h.lower

local notation "V" => UFrame.omega.prod U

/-- Truncating at fresh thresholds `n`, where the removed prefix `K`
maximizes degree minus `n` times rank. -/
theorem truncate (h : OneSided U A) (K Q : ℕ × I → R.Bundle)
    (inc : ∀ j, Mor (K j).obj (A j.2).obj) (pr : ∀ j, Mor (A j.2).obj (Q j).obj)
    (hshort : ∀ᶠ j in (V).f, ShortExactA (inc j) (pr j))
    (hpref : ∀ᶠ j in (V).f, (A j.2).dPlus j.1 ≤ (K j).deg - j.1 * (K j).rank) :
    Arith.UI V Q ∧
    Tendsto (fun j => (A j.2).rank - (Q j).rank) (V).f (𝓝 0) ∧
    Tendsto (fun j => (A j.2).deg - (Q j).deg) (V).f (𝓝 (escape U A)) := by
  have hfst : Tendsto Prod.fst (V).f atTop :=
    (UFrame.omega.prodFst U).tendsto.mono_right UFrame.omega_le_atTop
  have hsnd : Tendsto Prod.snd (V).f U.f := (UFrame.omega.prodSnd U).tendsto
  have rk (X : R.Bundle) : R.rk X.obj = X.rank := R.rank_iso X.iso
  have rk0 (X : R.Bundle) : 0 ≤ X.rank := R.rank_nonneg _
  have hmono (t : ℝ) :
      ∀ᶠ j in (V).f, (K j).deg - t * (K j).rank ≤ (A j.2).dPlus t := by
    filter_upwards [hshort] with j hj
    rw [← rk]
    exact (A _).monic_le_dPlus hj.monic _
  have hr : Tendsto (fun j => (K j).rank) (V).f (𝓝 0) := by
    obtain ⟨b,hb⟩ := h.bound
    refine tendsto_order.mpr ⟨fun _ he => .of_forall fun _ => he.trans_le (rk0 _), ?_⟩
    intro ε he
    obtain ⟨n,hn⟩ := exists_nat_gt (b/ε)
    filter_upwards [hpref, hmono 0, hsnd.eventually hb, hfst.eventually (eventually_ge_atTop n)]
      with j hj hj' hb hnj
    by_contra! hge
    have hmul : b < j.1 * (K j).rank := (div_lt_iff₀ he).mp hn |>.trans_le
      (mul_le_mul (Nat.cast_le.mpr hnj) hge he.le (Nat.cast_nonneg _))
    linarith [(A j.2).dPlus_nonneg j.1]
  have hd : Tendsto (fun j => (K j).deg) (V).f (𝓝 (escape U A)) := by
    rw [tendsto_order]
    constructor
    · intro b hb
      have hgt : ∀ᶠ j in (V).f, b < (A j.2).dPlus j.1 := by
        rw [UFrame.eventually_prod]
        exact .of_forall fun n => eventually_lt (A := A) (U := U) n hb
      filter_upwards [hpref,hgt] with j hj hgt
      exact hgt.trans_le (hj.trans (sub_le_self _
        (mul_nonneg (Nat.cast_nonneg _) (rk0 _))))
    · intro b hb
      obtain ⟨c,hc,hcb⟩ := exists_between hb
      obtain ⟨t,ht⟩ := h.upper hc
      have ht' := hr.const_mul t
      rw [mul_zero] at ht'
      filter_upwards [hmono t, hsnd.eventually ht,
        ht'.eventually (gt_mem_nhds (sub_pos.mpr hcb))] with j hj hj' hj''
      linarith
  have hrk : ∀ᶠ j in (V).f, (A j.2).rank = (K j).rank + (Q j).rank :=
    hshort.mono fun _ hj => by simp only [← rk]; exact R.rk_exact hj
  have hdeg : ∀ᶠ j in (V).f, (A j.2).deg = (K j).deg + (Q j).deg :=
    hshort.mono fun _ hj => R.deg_exact hj
  have hneg (t : ℝ) : ∀ᶠ j in (V).f, (Q j).dNeg t ≤ (A j.2).dNeg t :=
    hshort.mono fun j hj => (A j.2).dNeg_epic _ hj.epic t
  refine ⟨uiMk ?_ ?_ ?_, hr.congr' (hrk.mono fun _ hj => eq_sub_of_add_eq hj.symm),
    hd.congr' (hdeg.mono fun _ hj => eq_sub_of_add_eq hj.symm)⟩
  · obtain ⟨c,hc⟩ := h.rank
    refine ⟨c, ?_⟩
    filter_upwards [hsnd.eventually hc,hrk] with j hj hj'
    linarith [rk0 (K j)]
  · intro ε he
    obtain ⟨t,ht⟩ := h.upper (lt_add_of_pos_right _ (half_pos he))
    refine ⟨t, ?_⟩
    have hd' := hd.sub (hr.const_mul t)
    rw [mul_zero, sub_zero] at hd'
    filter_upwards [hsnd.eventually ht, hd'.eventually
      (lt_mem_nhds (sub_lt_self _ (half_pos he))), hneg t, hrk, hdeg] with j h₁ h₂ h₃ h₄ h₅
    rw [Arith.Bundle.dNeg, Arith.Bundle.dNeg, h₄, h₅] at h₃
    change _ < (K j).deg - t * (K j).rank at h₂
    linarith only [h₁,h₂,h₃]
  · intro ε he
    obtain ⟨t,ht⟩ := h.lower ε he
    exact ⟨t, ((hneg t).and (hsnd.eventually ht)).mono (fun _ hj => hj.1.trans hj.2)⟩

end OneSided
end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
