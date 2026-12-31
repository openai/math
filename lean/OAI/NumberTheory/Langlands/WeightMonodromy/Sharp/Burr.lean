module

public import OAI.NumberTheory.Langlands.LocalWeil.Degree
import OAI.NumberTheory.Langlands.CycloFrob
import OAI.NumberTheory.Langlands.Uniformizer
import OAI.NumberTheory.Langlands.FiniteFrob
import OAI.NumberTheory.Langlands.LocalWeil.Dense
import Mathlib.FieldTheory.Galois.Infinite

/-!
# A tame root fixed by Frobenius
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sharp

noncomputable section

open Filter Topology WeilDegree LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n m : ℕ}

lemma act (hq : resCard K = 3) (g : LocalWeil K) (d : ℕ) (hd : deg g = d)
    (hm : ¬ (resChar K).val ∣ m) {v : AlgClosure K} (hv : v ^ m = 1) :
    toGalois K g v = v ^ (3 ^ d : ℕ) := by
  rw [← hq]
  exact AbsGal.apply_root_of_degree d (Multiplicative.toAdd.injective (by
    rw [degree_toGalois, ← deg_eq, hd, Int.cast_natCast]; rfl)) hm hv

private lemma ramified (y : AlgClosure K)
    (hf : toGalois K (frob _) y = y)
    (hy : y ∉ Set.range (algebraMap K (AlgClosure K))) :
    ∃ g : LocalWeil K, deg g = 0 ∧ toGalois K g y ≠ y := by
  by_contra! h
  apply hy
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
  intro σ
  obtain ⟨_, he, g, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_toGalois K σ) _
    (eventually_gal_apply_eq σ y)
  refine he.symm.trans ?_
  generalize hd : deg g = d
  let f := frob (LocalWeil K)
  have hg : deg (g / f ^ d) = 0 := by simp [hd, f]
  have hfd : toGalois K (f ^ d) y = y := by
    rw [map_zpow]
    exact (MulAction.stabilizer (AbsGal K) y).zpow_mem hf d
  rw [← div_mul_cancel g (f ^ d), map_mul, AlgEquiv.mul_apply, hfd]
  exact h _ hg

lemma exists_tame (hq : resCard K = 3)
    (hm : 1 < m) (hp : ¬ (resChar K).val ∣ 2 * m) :
    ∃ y : AlgClosure K, y ≠ 0 ∧ (∀ g, toGalois K g (y ^ m) = y ^ m) ∧
      toGalois K (frob _) y = y ∧
      ∃ g : LocalWeil K, deg g = 0 ∧ toGalois K g y ≠ y := by
  let a : K := uniformizer K
  have ha : IsUnif a := isUnif_uniformizer K
  let π := algebraMap K (AlgClosure K) a
  have hπ : π ≠ 0 := (map_ne_zero _).mpr ha.ne_zero
  have hm' : 0 < m := Nat.zero_lt_of_lt hm
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq π hm'
  have hx' : x ≠ 0 := fun e => by rw [e, zero_pow hm'.ne'] at hx; exact hπ hx.symm
  let σ := toGalois K (frob _)
  have hs : σ x ≠ 0 := (map_ne_zero _).mpr hx'
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (x / σ x) (by decide : 0 < 2)
  have hv' : v ^ (2 * m) = 1 := by
    rw [pow_mul, hv, div_pow, ← map_pow, hx, show σ π = π from σ.commutes _, div_self hπ]
  let y := x * v
  have hf : σ y = y := by
    have hfv : σ v = v ^ 2 * v := (act hq _ 1 (deg_frob _) hp hv').trans (pow_succ v 2)
    rw [show y = x * v from rfl, map_mul, hfv, hv, ← mul_assoc, mul_div_cancel₀ _ hs]
  have hy : (y ^ m) ^ 2 = π ^ 2 := by
    dsimp only [y]
    rw [mul_pow, hx, mul_pow, ← pow_mul' v, hv', mul_one]
  refine ⟨y, fun e => ?_, fun g => ?_, hf, ramified y hf ?_⟩
  · rw [e, zero_pow hm'.ne', zero_pow (by decide)] at hy
    exact pow_ne_zero _ hπ hy.symm
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h | h
    · rw [h]; exact (toGalois K g).commutes _
    · rw [h, map_neg]; exact congrArg Neg.neg ((toGalois K g).commutes _)
  · rintro ⟨b, hb⟩
    have he : (b ^ m) ^ 2 = a ^ 2 :=
      (algebraMap K (AlgClosure K)).injective (by rw [map_pow, map_pow, hb, map_pow]; exact hy)
    have e := congrArg ordInt he
    rw [← zpow_natCast, ← zpow_natCast a, ← zpow_natCast b, ordInt_zpow, ordInt_zpow,
      ordInt_zpow, ha.ordInt_eq] at e
    have hd : (m : ℤ) ∣ 1 := ⟨ordInt b, by omega⟩
    have : m ∣ 1 := by exact_mod_cast hd
    exact hm.ne (Nat.eq_one_of_dvd_one this).symm
