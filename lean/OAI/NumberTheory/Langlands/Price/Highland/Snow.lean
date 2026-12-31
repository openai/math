module

public import OAI.NumberTheory.Langlands.Price.Highland.Bands
public import OAI.NumberTheory.Langlands.Price.PeakAPI

/-!
# Fixed and scaled coefficient limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Highland

open Complex (I)
open Filter Topology Set
open DG CategoryTheory

variable {C : DGCat.{0}} [Stable C] {ι : Type} {U : UFrame ι}
  {K : BUP U (fun _ => C)} {p : Zoom K}

/-- Price convergence data along one representative. -/
structure Trail (p : Zoom K) (x : ι → C.Obj) (X : K.cat.Obj) : Prop extends p.Valid where
  costs {v} : v ∈ uhp →
    Tendsto (fun i => (p.comp v i).mass (x i)) U.f (𝓝 ((p.price v).mass X))
  charges {v} : v ∈ uhp →
    Tendsto (fun i => (p.comp v i).Z (x i)) U.f (𝓝 ((p.price v).Z X))

def scaled (p : Zoom K) (x : ι → C.Obj) (k : ℕ) : ℂ :=
  limUnder U.f (fun i => tight (p.δ i) p.d (p.F (x i)) k)

def fixed (p : Zoom K) (x : ι → C.Obj) (k : ℕ) : ℂ :=
  limUnder U.f (fun i => (p.F (x i)).coeff k)

lemma pos (h : p.Valid) : ∀ᶠ i in U.f, 0 < p.δ i := h.delta.eventually self_mem_nhdsWithin

lemma small (h : p.Valid) {a} (ha : 0 < a) : ∀ᶠ i in U.f, p.δ i ≤ a :=
  (h.delta.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds ha)

namespace Trail

private lemma compact {z : ι → ℂ} {r : ι → ℝ} {a b : ℝ} (ap : 0 < a)
    (hr : Tendsto r U.f (𝓝 b)) (h : ∀ᶠ i in U.f, a * ‖z i‖ ≤ r i) :
    Tendsto z U.f (𝓝 (limUnder U.f z)) := by
  obtain ⟨c,_,hc⟩ := (isCompact_closedBall (0 : ℂ) ((b+1)/a)).ultrafilter_le_nhds
    (U.ultra.map z) (le_principal_iff.mpr (by
      change ∀ᶠ i in U.f, z i ∈ _
      filter_upwards [h, hr.eventually (ge_mem_nhds (show b < b+1 by linarith))]
        with i h hin
      rw [Metric.mem_closedBall,dist_zero_right,le_div_iff₀' ap]
      exact h.trans hin))
  exact (limUnder_eq_iff ⟨c,hc⟩).mp rfl

variable {x : ι → C.Obj} {X : K.cat.Obj} (h : Trail p x X)
include h

lemma scaled_limit (k : ℕ) :
    Tendsto (fun i => tight (p.δ i) p.d (p.F (x i)) k) U.f (𝓝 (scaled p x k)) := by
  refine compact (pow_pos zero_lt_one k) ((h.costs (above zero_lt_one)).const_mul
    (band p.D)) ?_
  filter_upwards [pos h.toValid] with i hp
  simpa [Zoom.comp] using coeff_tight h.drop hp zero_lt_one (x i) k

lemma scaled_bound (k : ℕ) {t : ℝ} (tp : 0 < t) :
    t^k * ‖scaled p x k‖ ≤ band p.D * (t^p.d * (p.price (alt t)).mass X) := by
  apply le_of_tendsto_of_tendsto ((h.scaled_limit k).norm.const_mul _)
    (((h.costs (above tp)).const_mul _).const_mul _)
  filter_upwards [pos h.toValid] with i hp using coeff_tight h.drop hp tp (x i) k

lemma fixed_limit (k : ℕ) :
    Tendsto (fun i => (p.F (x i)).coeff k) U.f (𝓝 (fixed p x k)) := by
  refine compact (pow_pos h.drop.y_pos k)
    ((h.costs north).const_mul (toll p.D p.A * p.Y ^ p.d)) ?_
  filter_upwards [pos h.toValid, small h.toValid h.drop.y_pos] with i hp a
    using coeff_fixed h.drop hp a (x i) k

lemma fixed_bound (k : ℕ) :
    p.Y^k * ‖fixed p x k‖ ≤ toll p.D p.A * p.Y^p.d * (p.price I).mass X := by
  apply le_of_tendsto_of_tendsto ((h.fixed_limit k).norm.const_mul _) ((h.costs north).const_mul _)
  filter_upwards [pos h.toValid, small h.toValid h.drop.y_pos] with i hp a
    using coeff_fixed h.drop hp a (x i) k

lemma scaled_high {k : ℕ} (e : p.d ≤ k) :
    scaled p x k = (0 : ℂ)^(k-p.d) * fixed p x k := by
  have t : Tendsto (fun i => (p.δ i : ℂ)) U.f (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp
      (h.delta.mono_right nhdsWithin_le_nhds)
  refine tendsto_nhds_unique (h.scaled_limit k) (((t.pow _).mul (h.fixed_limit k)).congr' ?_)
  filter_upwards [pos h.toValid] with i hp
  simp [tight, div_eq_mul_inv, pow_sub₀ (p.δ i : ℂ) (by exact_mod_cast hp.ne') e]

lemma center : scaled p x p.d = fixed p x p.d := by simpa using h.scaled_high le_rfl

lemma fixed_low {k : ℕ} (e : k < p.d) : fixed p x k = 0 := by
  have t : Tendsto (fun i => (p.δ i : ℂ)) U.f (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp
      (h.delta.mono_right nhdsWithin_le_nhds)
  have b := (t.pow (p.d-k)).mul (h.scaled_limit k)
  rw [zero_pow (by omega),zero_mul] at b
  refine tendsto_nhds_unique (h.fixed_limit k) (b.congr' ?_)
  filter_upwards [pos h.toValid] with i hp
  have n : (p.δ i : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  dsimp [tight]
  rw [pow_sub₀ _ n e.le]
  field_simp

lemma scaled_only (r : p.Rigid X) {k : ℕ} (ne : k ≠ p.d) : scaled p x k = 0 := by
  rcases ne.lt_or_gt with e | e
  · obtain ⟨b,l⟩ := r
    have t : Tendsto (fun t : ℝ => band p.D * (t^(p.d-k)*b)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow (Nat.sub_ne_zero_of_lt e)] using
        (((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).pow (p.d-k)).mul_const b).const_mul (band p.D)
    apply norm_le_zero_iff.mp
    apply ge_of_tendsto t
    filter_upwards [self_mem_nhdsWithin] with t (tp : 0 < t)
    apply le_of_mul_le_mul_left _ (pow_pos tp k)
    apply (h.scaled_bound k tp).trans
    rw [mul_left_comm (t^k),← mul_assoc (t^k),← pow_add,Nat.add_sub_of_le e.le]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (l t tp) (pow_nonneg tp.le _)) band_pos.le
  · rw [h.scaled_high e.le, zero_pow (by omega),zero_mul]

end Trail

end OAI.NumberTheory.Langlands.Price.Highland
