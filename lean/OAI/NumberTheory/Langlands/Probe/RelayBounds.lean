module

public import OAI.NumberTheory.Langlands.Probe.TraceAt
public import OAI.NumberTheory.Langlands.Probe.Relay
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Propagation through evaluation at different widths
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory Filter Topology

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {C D A B : TriCat.{0}}
  {Γ : (ι → ℚ) → C ⥤ A} {Δ : (ι → ℚ) → D ⥤ B}
  {P : Price A} {Q : Price B} {F : C ⥤ D} {a b : ℝ}
  {V : (ι → ℂ) → Price C} {W : (ι → ℂ) → Price D}
  {z w : ι → ℂ}

lemma Model.recover_many (m : Model d Γ P V) (hz : z ∈ upper) (c : (ι → ℚ) → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : C) (e : ℝ), 0 ≤ e →
      (∀ x, P.mass ((Γ x).obj X) ≤ c x * e) → (V z).mass X ≤ K * e := by
  obtain ⟨s,J,j,b⟩ := m.recover_mass hz
  obtain ⟨N,hN⟩ := (s.finite_toSet.image c).bddAbove
  refine ⟨J * max 1 N, by positivity, fun X e he hx => ?_⟩
  rw [mul_assoc]
  refine b X _ (by positivity) (fun x h => (hx x).trans ?_)
  exact mul_le_mul_of_nonneg_right ((hN ⟨x,h,rfl⟩).trans (le_max_right ..)) he

namespace Relay

variable (r : Relay Γ Δ P Q F a b) (v : View d Γ P V) (m : Model d Δ Q W)

include r v m

lemma mass_bound (hz : z ∈ upper) (hw : w ∈ upper) :
    ∃ K : ℝ, ∀ X, (W w).mass (F.obj X) ≤ K * (V z).mass X := by
  choose E _ e using v.eval_mass hz
  choose T pos t using r.mass
  obtain ⟨K,_,k⟩ := m.recover_many hw (fun x => T x * E x)
  refine ⟨K, fun X => k _ _ ((V z).mass_nonneg X) (fun x => (t x X).trans ?_)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (e x X) (pos x).le

lemma high_of (hz : z ∈ upper) (hw : w ∈ upper) {l : ℝ} (y : ι → ℚ)
    (loss : right d z (real y) + left d w (real y) + a < l)
    {p X} (h : (V z).Ge p X) :
    (W w).High (p-l) (F.obj X) := by
  obtain ⟨u, lo, hi⟩ := exists_between
    (show p-l+left d w (real y) < p-right d z (real y)-a by linarith)
  refine m.recover_ge hw (p := u) y ?_ (by linarith)
  have e : Continuous (fun x => p-right d z (real x)-a) :=
    (continuous_const.sub ((continuous_right d hz).comp continuous_real)).sub continuous_const
  filter_upwards [(e.tendsto y).eventually (lt_mem_nhds hi)] with x hx
  intro _ lt
  exact r.ge (v.eval_ge hz x h) (lt.trans hx)

lemma low_of (hz : z ∈ upper) (hw : w ∈ upper) {l : ℝ} (y : ι → ℚ)
    (loss : left d z (real y) + right d w (real y) + b < l)
    {p X} (h : (V z).Low p X) :
    (W w).Low (p+l) (F.obj X) := by
  obtain ⟨u, lo, hi⟩ := exists_between
    (show p+left d z (real y)+b < p+l-right d w (real y) by linarith)
  refine (W w).low_mono (m.recover_low hw (p := u) y ?_) (by linarith)
  have e : Continuous (fun x => p+left d z (real x)+b) :=
    (continuous_const.add ((continuous_left d hz).comp continuous_real)).add continuous_const
  filter_upwards [(e.tendsto y).eventually (gt_mem_nhds lo)] with x hx
  exact Q.low_mono (r.low (v.eval_low hz x h)) (le_of_lt hx)

/-- A crude uniform bound (used before invoking the maximum principle). -/
lemma global_bound :
    ∃ L : ℝ, ∀ z ∈ upper, ∀ w ∈ upper, (V z).Strict (W w) F L := by
  let t : ι → ℝ := real 0
  refine ⟨2 * (dim d : ℝ) + max a b + 1, fun z hz w hw => ⟨?_, ?_⟩⟩
  · intro p X h
    exact r.high_of v m hz hw 0
      (by linarith [right_le d hz t, left_le d hw t, le_max_left a b]) ((V z).high_ge h)
  · intro p X
    exact r.low_of v m hz hw 0
      (by linarith [left_le d hz t, right_le d hw t, le_max_right a b])

lemma mapBounded (hz : z ∈ upper) (hw : w ∈ upper) :
    (V z).MapBounded (W w) F := by
  obtain ⟨L, h⟩ := r.global_bound v m
  exact ⟨⟨L, (h z hz w hw).sends⟩, r.mass_bound v m hz hw⟩

lemma edge_high (hz : z ∈ upper) (u : ℝ) {s t : ℝ} (lt : t < s) {l} (hl : a < l) :
    ∀ᶠ w in 𝓝[Price.uhp] (u : ℂ), ∀ ⦃p X⦄, (V (traceAt z s w)).High p X →
      (W (traceAt z t w)).High (p-l) (F.obj X) := by
  obtain ⟨y, lo, hi⟩ := between_spot hz (show u+t < u+s by linarith)
  have loss := ((trace_right d lo).add (trace_left d hz hi)).add_const a
  rw [zero_add, zero_add] at loss
  filter_upwards [loss.eventually (gt_mem_nhds hl), self_mem_nhdsWithin] with w lw hw
  intro p X h
  exact r.high_of v m (traceAt_upper hz _ hw) (traceAt_upper hz _ hw) y lw
    ((V _).high_ge h)

lemma edge_low (hz : z ∈ upper) (u : ℝ) {s t : ℝ} (lt : s < t) {l} (hl : b < l) :
    ∀ᶠ w in 𝓝[Price.uhp] (u : ℂ), ∀ ⦃p X⦄, (V (traceAt z s w)).Low p X →
      (W (traceAt z t w)).Low (p+l) (F.obj X) := by
  obtain ⟨y, lo, hi⟩ := between_spot hz (show u+s < u+t by linarith)
  have loss := ((trace_left d hz hi).add (trace_right d lo)).add_const b
  rw [zero_add, zero_add] at loss
  filter_upwards [loss.eventually (gt_mem_nhds hl), self_mem_nhdsWithin] with w lw hw
  intro p X
  exact r.low_of v m (traceAt_upper hz _ hw) (traceAt_upper hz _ hw) y lw

end Relay
end OAI.NumberTheory.Langlands.Probe
