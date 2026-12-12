module

public import OAI.NumberTheory.Vojta.Geometry.JetCounting.Deviation
import OAI.NumberTheory.Vojta.Geometry.JetCounting.ExponentialMoment
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Concentration on a weighted simplex

Condition the moment bound on fixed energy plus slack. Some fiber has
uniformly bounded average exp((q/2) err). Since q D → ∞ (harmonic
series), this gives arbitrarily tight concentration even with any
fixed exponential penalty on err/D.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real

lemma positive_fiber {α β : Type} (g : α → β) {f : α → ℝ} {x : ℝ}
    (h : HasSum f x) (hx : 0 < x) :
    ∃ b, 0 < ∑' a : {a // g a = b}, f a := by
  by_contra! hn
  exact hx.not_ge ((h.tsum_fiberwise g).nonpos hn)

lemma condition {α β : Type} (w : α → β) (f : β → ℝ) (g : α → ℝ) {c : ℝ}
    (h : Tilt (fun a => f (w a)) g c) :
    ∃ b, ∃ _ : Fintype {a // w a = b},
      0 < ∑ a : {a // w a = b}, (c + 1 - exp (g a)) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨b, hb⟩ := positive_fiber w ((hx'.mul_left (c+1)).sub hy') (by linarith)
  have : Finite {a // w a = b} := by
    by_contra! hinf
    apply exp_ne_zero (f b)
    rw [← summable_const_iff (β := {a // w a = b})]
    refine (hx'.summable.subtype (fun a => w a = b)).congr fun a => ?_
    exact congrArg (fun y => exp (f y)) a.property
  let := Fintype.ofFinite {a // w a = b}
  refine ⟨b, inferInstance, (mul_pos_iff_of_pos_left (exp_pos (f b))).mp ?_⟩
  rw [Finset.mul_sum]
  rw [tsum_fintype] at hb
  apply lt_of_lt_of_eq hb
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [a.property, exp_add]
  ring

variable {I : Type} [Fintype I] {m p : ℕ} {D q : ℝ}

def proj (t : ℕ) : {x : Exps I m × ℕ // total p x = t} ↪ Exps I m where
  toFun x := x.val.1
  inj' := by
    rintro ⟨⟨e, n⟩, hn⟩ ⟨⟨f, l⟩, hl⟩ (hef : e = f)
    subst f
    have : n = l := Nat.add_left_cancel (hn.trans hl.symm)
    subst l
    rfl

lemma moment_grid (I : Type) [Fintype I] (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    ∃ E : ℝ, ∃ g : Finset (Exps I m),
      (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
      0 < ∑ e ∈ g, (bound I + 1 - exp (q/2 * err p D E e)) := by
  obtain ⟨t, inst, h⟩ := condition (total p) (fun t => -q * t) _
    (tilt_total (I := I) hp hq small hD)
  refine ⟨t, Finset.univ.map (proj (p := p) t), ?_, ?_⟩
  · intro e
    rw [Finset.mem_map, ← cast_natEnergy, Nat.cast_le]
    constructor
    · rintro ⟨⟨⟨e, n⟩, h⟩, _, rfl⟩
      exact (Nat.le_add_right _ n).trans h.le
    · rintro h
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
      exact ⟨⟨(e, n), hn.symm⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map]
    apply lt_of_lt_of_eq h
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [x.property]
    rfl

variable {a b c τ θ B : ℝ}

lemma charge {x z : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hx : x ≤ θ * z) (y : ℝ) (hy : 1 ≤ y + θ * exp z) :
    (a+c) * θ * (B - exp z) ≤ c * y - a * exp x := by
  have hexp : exp x ≤ 1 + θ * exp z := by
    apply (exp_le_exp.mpr hx).trans
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ z)
      (sub_nonneg.mpr hθ') hθ.le (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
    exact h.trans (add_le_add_left (sub_le_self _ hθ.le) _)
  have h₁ := mul_le_mul_of_nonneg_left hy hc.le
  have h₂ := mul_le_mul_of_nonneg_left hexp ha
  linarith

lemma charge_err {r : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hq : 0 < q) (hD : 0 < D)
    (hb : b ≤ θ * (q*D) / 2) (hτ : 1 ≤ θ * (q*D) / 2 * τ) (hr : 0 ≤ r) :
    (a+c) * θ * (B - exp (q/2 * r)) ≤
      c * (if r ≤ τ*D then 1 else 0) - a * exp (b * (r / D)) := by
  apply charge ha hc hθ hθ' hcost
  · calc
      _ ≤ θ * (q*D) / 2 * (r / D) := by gcongr
      _ = _ := by field_simp
  · split
    · exact le_add_of_nonneg_right (by positivity)
    · next hr =>
      rw [zero_add]
      calc
        _ ≤ θ * (q/2 * (τ*D)) := hτ.trans_eq (by ring)
        _ ≤ θ * (q/2 * r) := by gcongr; exact le_of_not_ge hr
        _ ≤ _ := by
          gcongr
          exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

lemma concentrated_of_rate (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * (bound I + 1) ≤ c - a)
    (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (rate : q * D = oddH m)
    (hb : b ≤ θ * oddH m / 2) (hτ : 1 ≤ θ * oddH m / 2 * τ) :
    Concentrated I m p D b τ a c := by
  obtain ⟨E, g, hg, hpos⟩ := moment_grid I hp hq small rate
  refine ⟨E, g, hg, ?_⟩
  have count : ((good g p D E τ).card : ℝ) =
      ∑ e ∈ g, if err p D E e ≤ τ * D then (1 : ℝ) else 0 := by
    rw [good, ← Finset.sum_filter]
    simp
  rw [count, ← sub_pos, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply lt_of_lt_of_le (mul_pos (show 0 < (a+c)*θ by positivity) hpos)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← rate] at hb hτ
  apply charge_err ha hc hθ hθ' hcost hq hD hb hτ
  exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sub_nonneg.mpr ((hg e).mp he))

open Filter

lemma grows : Tendsto oddH atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (show (0 : ℝ) < 1/2 by norm_num))
  intro n
  rw [Finset.mul_sum, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2*(j : ℝ)+1))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_mul_div_comm, one_mul]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma exists_theta (ha : 0 ≤ a) (hac : a < c) (hB : 0 < B) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (a+c) * θ * B ≤ c - a := by
  have : 0 < a+c := by linarith
  have : 0 < c-a := by linarith
  refine ⟨min 1 ((c - a) / ((a+c)*B)), by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm (a+c), mul_assoc, ← le_div_iff₀ (by positivity)]
  exact min_le_right _ _

public theorem concentration : Concentration := by
  intro I _ b τ a c _ hτ ha hac
  obtain ⟨θ, hθ, hθ', hcost⟩ :=
    exists_theta ha hac (show 0 < bound I + 1 by unfold bound; positivity)
  have hb : Tendsto (fun m => θ * oddH m / 2) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact (grows.const_mul_atTop hθ).atTop_mul_const (by positivity)
  apply eventually_atTop.mp
  filter_upwards [grows.eventually (eventually_gt_atTop 0),
    hb.eventually (eventually_ge_atTop b),
    (hb.atTop_mul_const hτ).eventually (eventually_ge_atTop 1)] with m hm hm₁ hm₂
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (oddH m * m^2)
  refine ⟨T₀, fun T p hT hp => ?_⟩
  have hT' := hT₀.trans_le (Nat.cast_le.mpr hT)
  have : 0 < (T : ℝ) := lt_of_le_of_lt (by positivity) hT'
  have hD : 0 < T * (p : ℝ)^m := by positivity
  refine concentrated_of_rate ha (ha.trans_lt hac) hθ hθ' hcost hp (div_pos hm hD) hD
    ?_ (div_mul_cancel₀ _ hD.ne') hm₁ hm₂
  field_simp
  exact hT'.le

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
