module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Sensor
public import Mathlib.Analysis.Normed.Field.Lemmas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Module

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def Mist (f : End R M) (a : R) : Prop :=
  ∀ x, ∃ n : ℕ, ((f - a • 1)^n) x = 0

namespace Mist

variable {f : End R M} {a b : R}

lemma ker (h : Mist f a) (hba : IsUnit (b - a)) {x}
    (hx : f x = b • x) : x = 0 := by
  have e (n : ℕ) : ((f - a • 1)^n) x = (b - a)^n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', End.mul_apply, ih, map_smul]
      simp [hx, ← sub_smul, smul_smul, mul_comm]
  obtain ⟨n, hn⟩ := h x
  rw [e] at hn
  exact (hba.pow n).smul_eq_zero.mp hn

lemma injective (h : Mist f a) (hba : IsUnit (b - a)) :
    Function.Injective (f - b • 1 : End R M) :=
  (injective_iff_map_eq_zero _).mpr fun _ hx => h.ker hba (sub_eq_zero.mp hx)

lemma surjective (h : Mist f a) (hba : IsUnit (b - a)) :
    Function.Surjective (f - b • 1 : End R M) := by
  intro x
  let S := LinearMap.range (f - b • 1)
  change x ∈ S
  obtain ⟨n, hn⟩ := h x
  induction n generalizing x with
  | zero =>
    rw [pow_zero, End.one_apply] at hn
    rw [hn]; exact S.zero_mem
  | succ n ih =>
    rw [pow_succ, End.mul_apply] at hn
    have hm := S.sub_mem (ih _ hn) (show (f - b • 1) x ∈ S from ⟨x, rfl⟩)
    have hm' : (b - a) • x ∈ S := by simpa [sub_smul] using hm
    obtain ⟨u, hu⟩ := hba
    rw [← hu] at hm'
    have e := S.smul_mem (u⁻¹ : Rˣ).val hm'
    rwa [← mul_smul, u.inv_mul, one_smul] at e

private lemma powered {u v : End R M} (hc : Commute u v) {x}
    (hx : u x = v x) (n : ℕ) : (u^n) x = (v^n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', End.mul_apply, ih, ← End.mul_apply, (hc.pow_right n).eq,
      End.mul_apply, hx, ← End.mul_apply, pow_succ]

lemma via (h : ∀ x, ∃ (g : End R M) (c : R), Commute f g ∧ f x = g x ∧ a • x = c • x ∧
    ∃ n : ℕ, ((g - c • 1)^n) x = 0) : Mist f a := by
  intro x
  obtain ⟨g, c, hc, hx, he, n, hn⟩ := h x
  refine ⟨n, (powered ?_ ?_ n).trans hn⟩
  · exact (hc.sub_left ((Commute.one_left _).smul_left _)).sub_right
      ((Commute.one_right _).smul_right _)
  · simp [hx, he]

lemma common (h : Mist f a) (xs : Finset M) :
    ∃ n : ℕ, ∀ x ∈ xs, ((f - a • 1)^n) x = 0 := by
  choose n hn using h
  refine ⟨xs.sup n, fun x hx => ?_⟩
  have le : n x ≤ xs.sup n := Finset.le_sup hx
  rw [← Nat.sub_add_cancel le, pow_add, End.mul_apply, hn, map_zero]

attribute [local instance] Wave.deck Wave.tower

lemma near [TopologicalSpace R] [CompactSpace R] {L : Type} [NormedField L] [Algebra R L]
    [ContinuousSMul R L] (h : Mist f a) {S} (hS : Sense S)
    (hf : ∀ v ∈ S, f v ∈ S)
    {x : Wave R L M} (hx : x ∈ Wave.over L S) (hne : x ≠ 0)
    {α : L} (he : Wave.act L f x = α • x) :
    ‖α - algebraMap R L a‖ < 1 := by
  let u := f - a • 1
  have hs (n : ℕ) : ∀ v ∈ S, (u^n) v ∈ S := by
    induction n with
    | zero => rw [pow_zero]; exact fun _ hv => hv
    | succ n ih =>
      rw [pow_succ]; exact fun _ hv => ih _ (S.sub_mem (hf _ hv) (S.smul_mem _ hv))
  have hu : Wave.act L u x = (α - algebraMap R L a) • x := by
    rw [sub_smul, algebraMap_smul, ← he]
    rfl
  obtain ⟨xs, -, hb⟩ := hS.listen_eigen hx hne (Metric.ball_mem_nhds _ zero_lt_one)
  obtain ⟨n, hn⟩ := h.common xs
  have hpow (k : ℕ) : Wave.act L (u^k) x = (α - algebraMap R L a)^k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, End.mul_apply, ih, map_smul, hu,
        smul_smul, pow_succ]
  have := hb _ _ (hs n) hn (hpow n)
  rw [Metric.mem_ball, dist_zero_right, norm_pow] at this
  exact lt_of_not_ge fun h' => this.not_ge (one_le_pow₀ h')

end Mist

open Filter
open scoped Topology

/-- Joint eigensystems in a smooth family vary continuously. -/
lemma Sense.continuous_eigen [TopologicalSpace R] [CompactSpace R]
    {L : Type} [NormedField L] [Algebra R L] [ContinuousSMul R L]
    {G : Type} [TopologicalSpace G]
    {S : Submodule R M} (hS : Sense S)
    (u : G → End R M) (hs : ∀ g, ∀ v ∈ S, u g v ∈ S)
    (hu : ∀ v g, ∀ᶠ k in 𝓝 g, u k v = u g v)
    {x : Wave R L M} (hx : x ∈ Wave.over L S) (hne : x ≠ 0)
    {a : G → L} (he : ∀ g, Wave.act L (u g) x = a g • x) :
    Continuous a := by
  refine continuous_iff_continuousAt.mpr fun g => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨xs, -, hb⟩ := hS.listen_eigen hx hne (Metric.ball_mem_nhds _ hε)
  have hall : ∀ᶠ k in 𝓝 g, ∀ v ∈ xs, u k v = u g v :=
    (eventually_all_finset xs).mpr fun v _ => hu v g
  filter_upwards [hall] with k hk
  have := hb (u k - u g) (a k - a g)
    (fun _ hv => S.sub_mem (hs _ _ hv) (hs _ _ hv))
    (fun _ hv => sub_eq_zero.mpr (hk _ hv))
    (by rw [map_sub, LinearMap.sub_apply, he, he, sub_smul])
  rwa [Metric.mem_ball, dist_zero_right, ← dist_eq_norm] at this
