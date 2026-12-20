module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Stretch
public import OAI.NumberTheory.RankCircuits.XL.Classic.Growth
public import OAI.NumberTheory.RankCircuits.XL.Classic.Probe

/-! From tile formulas to modularity, in two regimes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Analytic Quasi Auto Duet

theorem Atlas.roughHecke (A : Atlas) {B : ℕ} (hB : 2 ≤ B)
    (hg : ∀ q : Nat.Primes, B < q.val → A.good q) :
    RoughHecke B (A.cut B) where
  two_le := hB
  one := A.cut_one B
  support n q hd hq := by rw [cut, ite_eq_right fun h => not_lt.mpr hq (h q hd)]
  growth := ⟨2, fun n =>
    (A.cut_growth B n).trans (pow_le_pow_left₀ (Int.natCast_nonneg _) (by omega) _)⟩
  hecke q hq n := by rw [A.cut_prime q hq]; exact A.cut_rec_good q hq (hg q hq) n

/-- Variable-depth torsion tile formulas. -/
theorem Atlas.probed [Lantern] [Criterion] (A : Atlas)
    (p : Nat.Primes) {B N C : ℕ}
    (hB : 2 ≤ B) (hg : ∀ q : Nat.Primes, B < q.val → A.good q)
    (hN : 0 < N)
    (hp : ∀ r : ℕ, 0 < r → Nonempty (Probe p (A.cut B) N r (C*r))) :
    A.WeakMod := by
  let : NeZero N := ⟨hN.ne'⟩
  have ha : Approx p (loud p) (A.cut B) := by
    refine ⟨2, by decide, N^2, N, C+2, by positivity, hN, fun r hr => ?_⟩
    obtain ⟨P⟩ := hp r hr
    exact P.approx (by rw [Nat.add_mul]; omega)
  obtain ⟨M,hM,h⟩ := Criterion.modular (loud_nonarch p) (loud_p p) (A.roughHecke hB hg) ha
  obtain ⟨f,hf⟩ := mem_hol.mp h
  refine ⟨B,M,hM,f, fun z => ?_⟩
  simpa only [coeff_intSeries] using hf z

/-- Fixed-resolution tile formulas. -/
theorem tiles_modular [Lantern] (N : ℕ) (hN : 0 < N) :
    ∃ M : ℕ, 0 < M ∧
      ∀ (w : X → ℂ), (∀ x, ¬(∀ i, res N x i ≠ 0) → w x = 0) →
      (∀ x y, res N x = res N y → w x = w y) →
      ∀ (a : ℕ → ℂ),
      (∀ n, (if 2 ∣ n then a (n/2) else 0) = ∑ x ∈ tiles n, sign x • w x) →
      Records M a := by
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨M,hM,hs⟩ := un_stretch (N^2) (by decide : 0 < 2)
  refine ⟨M,hM,fun w hw hper a ha => hs a ?_⟩
  obtain ⟨f,hf⟩ := mem_hol.mp (render_hol w hw hper)
  refine ⟨f,fun z => ?_⟩
  simpa only [coeff_render, ha, zsmul_eq_mul] using hf z

end OAI.NumberTheory.RankCircuits.XL.Classic
