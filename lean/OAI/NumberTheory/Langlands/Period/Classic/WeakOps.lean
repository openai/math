module
import Mathlib.Analysis.Normed.Operator.Banach
public import OAI.NumberTheory.Langlands.Period.Classic.Limits
public import OAI.NumberTheory.Langlands.Period.Closure

/-!
# PD dictionary supplement: compatibility with ring operations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Classic

open _root_.OAI.NumberTheory.Langlands.Witt ArithmeticGeometry.Langlands.FF Filter Topology

variable {p : ℕ} [Fact p.Prime]
set_option autoImplicit false
open scoped ArithmeticGeometry.Langlands.FF.Canonical Period.Canonical
open BdRPlus

lemma jet_lattice (p : ℕ) [Fact p.Prime] (d : ℕ) :
    ∀ᶠ x in 𝓝 (0 : Jet p d), ∃ a, x = jet p d (ofAinf p a) := by
  have op : IsOpenMap (proj p d) :=
    ContinuousLinearMap.isOpenMap
      (⟨(proj p d).toLinearMap, continuous_proj p d⟩ :
        deRham.circle p →L[ℚ_[p]] Jet p d)
      (proj_surjective p d)
  rw [← map_zero (proj p d), ← op.map_nhds_eq (continuous_proj p d).continuousAt,
    eventually_map]
  filter_upwards [deRham.eventual_integral d] with x hx
  obtain ⟨a, ha⟩ := hx
  exact ⟨a, by rwa [← jet_ofCircle, jet_eq]⟩

theorem weakLimit_iff {f : ℕ → BdRPlus p} {x} :
    WeakLimit f x ↔ ∀ d, Tendsto (fun n => jet p d (f n)) atTop (𝓝 (jet p d x)) := by
  refine ⟨WeakLimit.tendsto, fun h d m => ?_⟩
  have lim : Tendsto (fun n => jet p d (scale p m • (x - f n))) atTop (𝓝 0) := by
    simpa using ((h d).const_sub (jet p d x)).const_smul (scale p m)
  filter_upwards [lim.eventually (jet_lattice p d)] with n hn
  obtain ⟨a, ha⟩ := hn
  exact ⟨a, (jet_eq ..).mp ha⟩

theorem weakLimit_const (x : BdRPlus p) : WeakLimit (fun _ => x) x :=
  weakLimit_iff.mpr fun _ => tendsto_const_nhds

theorem weakLimit_ops {f g : ℕ → BdRPlus p} {x y}
    (hx : WeakLimit f x) (hy : WeakLimit g y) :
    WeakLimit (fun n => f n - g n) (x - y) ∧ WeakLimit (fun n => f n * g n) (x * y) := by
  simp only [weakLimit_iff, map_sub, map_mul] at *
  exact ⟨fun d => (hx d).sub (hy d), fun d => (hx d).mul (hy d)⟩

theorem scale_bound_iff (x : Q p) (n : ℕ) :
    Bound (scale p n • x) ↔ ∃ y ∈ integral p, x = (p:Q p) ^ n * y := by
  have h : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have iff (y : Q p) : x = (p:Q p) ^ n * y ↔ scale p n • x = y := by
    rw [scale, inv_smul_eq_iff₀ (pow_ne_zero _ h), Algebra.smul_def, map_pow, map_natCast]
  simp_rw [iff]
  exact (exists_eq_right').symm

end OAI.NumberTheory.Langlands.Period.Classic
