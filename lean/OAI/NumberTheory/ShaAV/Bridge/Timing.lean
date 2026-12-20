module

public import OAI.NumberTheory.ShaAV.SF.Base
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Bertrand

/-!
# Synchronizing parameters and periods

Adapted from `ShaFiniteness.Spec.{Timing,Cube}`, with dimension factor and
slightly stronger lower bound.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open Real Filter

structure Timing (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes) (m : ℕ) : Prop where
  clean : p ∉ S
  low : u.P ≤ log p.val
  high : log p.val ≤ 2 * u.P
  ple : p.val ≤ m
  lo : 2 * u.P ^ 101 ≤ log m
  hi : log m ≤ u.P ^ 103

variable {g : ℕ}

private lemma dyadic (hg : 0 < g) {P : ParamV → Prop} (h : ∀ᶠ u in largeV g, P u) :
    ∀ᶠ m : ℕ in atTop, ∃ u, P u ∧ 2 * u.P ^ 101 ≤ log m ∧ log m ≤ u.P ^ 103 := by
  let D := 10200 * log 2 * g * (1 + g)
  let f (m : ℕ) := log (log m) / D
  have hlog : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hf : Tendsto f atTop atTop :=
    (tendsto_log_atTop.comp hlog).atTop_div_const (by unfold D; positivity)
  filter_upwards [
    (tendsto_nat_floor_atTop.comp hf).eventually (ParamV.realize hg h),
    hf.eventually (eventually_ge_atTop 0),
    hlog.eventually (eventually_gt_atTop 0)
  ] with m hm h0 hpos
  obtain ⟨u, hui, hud, hu⟩ := hm
  have hlo : (u.i : ℝ) ≤ f m := hui.symm ▸ Nat.floor_le h0
  have hhi : f m < (u.i : ℝ) + 1 := hui.symm ▸ Nat.lt_floor_add_one _
  have lp : log u.P = (u.i : ℝ) * D / 102 := by
    rw [u.P_eq, Real.log_pow]
    change _ * log (u.r : ℝ) = _
    rw [u.r_eq, Nat.cast_pow, Real.log_pow, u.t_eq, hud]
    unfold D
    push_cast
    ring
  have dp : 0 < D := by unfold D; positivity
  have low : log u.P * 102 ≤ log (log m) := by
    rw [lp, div_mul_cancel₀ _ (by norm_num)]
    exact (le_div_iff₀ dp).mp hlo
  have high : log (log m) ≤ log u.P * 102 + D := by
    rw [lp, div_mul_cancel₀ _ (by norm_num), ← add_one_mul]
    exact (div_le_iff₀ dp).mp hhi.le
  have tiny : D ≤ log u.P := by
    unfold D
    rw [← hud]
    money only
  refine ⟨u, hu, ?_, ?_⟩
  · money only [low, hpos]
  · money -zeta only [high, tiny]

private lemma pick_prime (u : ParamV) :
    ∃ p : Nat.Primes, u.P ≤ log p.val ∧ log p.val ≤ 2 * u.P := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul_eventually ⌈exp u.P⌉₊
    (by money only [Nat.le_ceil (exp u.P)])
  refine ⟨⟨p, hp⟩, show u.P ≤ log p from ?_, show log p ≤ _ from ?_⟩
  · money only [hlo, Nat.le_ceil (exp u.P)]
  · money only [hhi, hp.pos, Nat.ceil_lt_add_one (exp_pos u.P).le]

lemma timing (hg : 0 < g) (S : Finset Nat.Primes) {P : ParamV → Prop} (h : ∀ᶠ u in largeV g, P u) :
    ∀ᶠ m in atTop, ∃ u, P u ∧ ∃ p, Timing S u p m := by
  have hout : ∀ᶠ u in largeV g, ∀ p ∈ S, log p.val < u.P := by
    rw [eventually_all_finset]
    exact fun _ _ => ParamV.tendsto_P.eventually (eventually_gt_atTop _)
  filter_upwards [dyadic hg (h.and hout), eventually_gt_atTop 0] with m hm hpos
  obtain ⟨u, ⟨hu, hout⟩, hl, hh⟩ := hm
  obtain ⟨p, hlo, hhi⟩ := pick_prime u
  exact ⟨u, hu, p, fun h => (hout p h).not_ge hlo, hlo, hhi,
    by money only [hpos, hhi, hl], hl, hh⟩

/-! ## Binary cube and scale weights -/

/-- One switch request. -/
structure Job (u : ParamV) where
  edge : Fin u.d → ℤ
  valid : IsEdgeV edge
  τ : u.Γ

variable {u : ParamV}

instance : Finite (Job u) := by
  let f (j : Job u) : {e // IsEdgeV (u := u) e} × u.Γ := (⟨_, j.valid⟩, j.τ)
  have : {e | IsEdgeV (u := u) e}.Finite :=
    (Set.Finite.pi' (fun _ => Set.finite_Icc (-1:ℤ) 1)).subset fun _ h i => abs_le.mp (h.1 i)
  have : Finite {e // IsEdgeV (u := u) e} := this.to_subtype
  exact Finite.of_injective f (by rintro ⟨⟩ ⟨⟩; simp [f])

def bitWeight (i : Fin u.d) : ℤ := 2 ^ (i : ℕ)

def Job.weight (j : Job u) : ℤ := ∑ i, j.edge i * bitWeight i

/-- All requests made up front. -/
abbrev Requests (u : ParamV) := Fin u.d ⊕ Job u

def scale : Requests u → ℤ := Sum.elim bitWeight Job.weight

private lemma edge_scale (e) (he : IsEdgeV (u := u) e) :
    (∑ i, e i * bitWeight i) ≠ 0 ∧ |∑ i, e i * bitWeight i| < 2 ^ u.d := by
  have digits (i) : ∃ a b : Fin 2, e i = (a:ℤ) - b := by
    have := abs_le.mp (he.1 i)
    exact ⟨⟨(e i).toNat, by omega⟩, ⟨(-e i).toNat, by omega⟩, by simp⟩
  choose a b hab using digits

  have ne : a ≠ b := fun h => he.2 (funext fun i => by rw [hab, h, sub_self]; rfl)
  rw [show (∑ i, e i * bitWeight i) =
      (finFunctionFinEquiv a : ℤ) - (finFunctionFinEquiv b : ℤ) by
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    simp [hab, bitWeight, sub_mul, Finset.sum_sub_distrib]]
  have : (↑(2 ^ u.d : ℕ) : ℤ) = 2 ^ u.d := by push_cast; rfl
  have := finFunctionFinEquiv.injective.ne ne
  rw [abs_lt]
  omega

lemma scale_bounds (i : Requests u) : scale i ≠ 0 ∧ |scale i| < 2 ^ u.d := by
  cases i with
  | inl i =>
    unfold scale
    rw [Sum.elim_inl, bitWeight, abs_of_pos (by positivity)]
    exact ⟨by positivity, pow_lt_pow_right₀ (by decide) i.isLt⟩
  | inr j => exact edge_scale j.edge j.valid

end SAV.Bridge
