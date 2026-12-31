module

public import OAI.NumberTheory.Langlands.RankedDegree
public import Mathlib.Topology.Instances.EReal.Lemmas
import OAI.Combinatorics.Langlands.StableFilter
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Supermodular optimization and penalties

As in P1 ambient (slopes) and P5 projection (`ret:clear`).
Given a supermodular upper-semicontinuous objective f (bounded above)
on a complete ranked lattice, optimize it subject to a constraint g=0
where g is also supermodular and upper-semicontinuous, nonpositive.

* `Supermodular.tendsto_penalty`: the penalized optimum sup(f+r*g)
  tends to the constrained optimum.
* `Supermodular.constrained_opt`: if feasible there are greatest and
  least constrained optimizers.
* `Supermodular.opt`: same in the unconstrained case.

We focus the filter successively at g=0 and at near-maximal values of f.
Sup/inf stability yields extremal cluster points by a Cauchy argument
using rank (see `OAI.Combinatorics.Langlands.StableFilter`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Supermodular

open Combinatorics.Langlands

open Filter Topology

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [MetricSpace L] [RankMetric L] [RankCC L] {f g : L → EReal}

variable (hf : Supermodular f) (hu : UpperSemicontinuous f)
  (hb : ∃ C : ℝ, ∀ x, f x ≤ C)
  (hg : Supermodular g) (hv : UpperSemicontinuous g) (hg0 : ∀ x, g x ≤ 0)

section
include hb
omit [Lattice L] [BoundedOrder L] [Ranked L] [MetricSpace L] [RankMetric L] [RankCC L] in
private theorem limsup_bound {p : Filter L} : limsup f p ≠ ⊤ := by
  obtain ⟨c,hc⟩ := hb
  exact ne_top_of_le_ne_top (EReal.coe_ne_top c)
    (limsup_le_of_le (h := .of_forall hc))
end

section
include hg hg0
omit [BoundedOrder L] [Ranked L] [MetricSpace L] [RankMetric L] [RankCC L] in
private theorem stableConstraint : LatticeStable (comap g (𝓝 0)) := by
  rw [← top_inf_eq (comap g (𝓝 0))]
  exact LatticeStable.top.focus hg (limsup_le_of_le (h := .of_forall hg0)) (by simp)
end

omit [Lattice L] [BoundedOrder L] [Ranked L] [MetricSpace L] [RankMetric L] [RankCC L] in
private theorem pure_le {x : L} {v : EReal} (h : f x = v) :
    pure x ≤ comap f (𝓝 v) :=
  map_le_iff_le_comap.mp (by simp [← h])

include hf hu hb hg hv hg0

theorem limsup_constraint :
    limsup f (comap g (𝓝 0)) = ⨆ x, ⨆ _ : g x = 0, f x := by
  apply le_antisymm
  · rcases eq_or_ne (comap g (𝓝 0)) ⊥ with h | h
    · simp [h]
    have : (comap g (𝓝 0)).NeBot := ⟨h⟩
    obtain ⟨x, hx, hx'⟩ := (stableConstraint hg hg0).exists_cluster_limsup_le hf hu
      (limsup_bound hb)
    have he : g x = 0 := (hg0 _).antisymm (le_eval_of_cluster hx (hv x) tendsto_comap)
    exact hx'.trans (le_iSup₂_of_le x he le_rfl)
  · refine iSup₂_le fun x hx => ?_
    have ht : Tendsto f (pure x) (𝓝 (f x)) := tendsto_comap.mono_left (pure_le rfl)
    rw [← ht.limsup_eq]
    exact limsup_le_limsup_of_le (pure_le hx)

/-- Greatest and least constrained optimizers. -/
theorem constrained_opt (h : ∃ x, g x = 0) :
    let S := {x | g x = 0 ∧ f x = ⨆ y, ⨆ _ : g y = 0, f y}
    (∃ x, IsGreatest S x) ∧ (∃ x, IsLeast S x) := by
  let p := comap g (𝓝 0)
  have : p.NeBot := by
    obtain ⟨x,hx⟩ := h
    exact NeBot.mono (by infer_instance) (pure_le hx)
  let v := limsup f p
  have hv' : v = _ := hf.limsup_constraint hu hb hg hv hg0
  let q := p ⊓ comap f (𝓝 v)
  have : q.NeBot := LatticeStable.neBot_focus f
  have hs : LatticeStable q :=
    (stableConstraint hg hg0).focus hf le_rfl (limsup_bound hb)
  intro S
  have he : S = {x | ClusterPt x q} := by
    ext x
    constructor
    · rintro ⟨he,hf⟩
      have : pure x ≤ q := le_inf (pure_le he) (pure_le (hf.trans hv'.symm))
      exact NeBot.mono (by infer_instance) (le_inf (pure_le_nhds x) this)
    · intro (hx : ClusterPt x q)
      have he := (hg0 _).antisymm (le_eval_of_cluster hx.of_inf_left (hv x) tendsto_comap)
      have hf := le_eval_of_cluster hx.of_inf_right (hu x) tendsto_comap
      exact ⟨he, le_antisymm (le_iSup₂_of_le x he le_rfl) (hv'.symm.trans_le hf)⟩
  rw [he]
  exact ⟨hs.exists_greatest_cluster, hs.exists_least_cluster⟩

omit hg hv hg0 in
/-- Greatest and least optimizers. -/
theorem opt :
    (∃ x, IsGreatest {x | f x = ⨆ y, f y} x) ∧
    (∃ x, IsLeast {x | f x = ⨆ y, f y} x) := by
  simpa using hf.constrained_opt hu hb (g := fun _ => 0) (fun _ _ => le_rfl)
    upperSemicontinuous_const (fun _ => le_rfl) ⟨⊥, rfl⟩

/-- Penalized values tend to the constrained optimum. -/
theorem tendsto_penalty :
    Tendsto (fun t : ℝ => ⨆ x, f x + ↑t * g x) atTop (𝓝 (⨆ x, ⨆ _ : g x = 0, f x)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact .of_forall fun t => hb.trans_le (iSup₂_le fun x hx =>
      le_iSup_of_le x (by rw [hx, mul_zero, add_zero]))
  intro b hb'
  rw [← hf.limsup_constraint hu hb hg hv hg0] at hb'
  obtain ⟨c, hc, hcb⟩ := EReal.exists_between_coe_real hb'
  have hev := eventually_lt_of_limsup_lt hc
  obtain ⟨s,hs,h⟩ := hev
  obtain ⟨z,hz,hsub⟩ := exists_Ioc_subset_of_mem_nhds hs ⟨⊥, by simp⟩
  obtain ⟨d,hzd,hd0⟩ := EReal.exists_between_coe_real hz
  obtain ⟨C,hC⟩ := hb
  have ht : ∀ᶠ t : ℝ in atTop, t * d ≤ c - C :=
    (tendsto_id.atTop_mul_const_of_neg (EReal.coe_neg'.mp hd0)).eventually
      (eventually_le_atBot _)
  filter_upwards [eventually_ge_atTop (0:ℝ), ht] with t ht ht'
  refine lt_of_le_of_lt (iSup_le fun x => ?_) hcb
  rcases lt_or_ge (d : EReal) (g x) with hx | hx
  · have hfc : f x < c := h (hsub ⟨hzd.trans hx, hg0 x⟩)
    exact (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr ht) (hg0 x))).trans hfc.le
  · refine (add_le_add (hC x)
      (mul_le_mul_of_nonneg_left hx (EReal.coe_nonneg.mpr ht))).trans ?_
    rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, add_comm]
    exact le_sub_iff_add_le.mp ht'

end OAI.NumberTheory.Langlands.Supermodular
