module

public import OAI.NumberTheory.Langlands.Tower.Move
public import OAI.NumberTheory.Langlands.Tower.Free

/-!
# Roots in the dense cover
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower.Cover

open Polynomial

section algebra

variable {C : Type} [NormedField C] {S : Set C} {T : Tower C S} (L : T.Cover)

public theorem solve {n : ℕ} (hn : 0 < n) (b : ℕ → L.B) :
    ∃ y : L.B, y ^ n + ∑ i ∈ Finset.range n, b i * y ^ i = 0 := by
  cases subsingleton_or_nontrivial L.B
  · exact ⟨0, Subsingleton.elim ..⟩
  let q := ∑ i ∈ Finset.range n, Polynomial.C (b i) * Polynomial.X ^ i
  have hq : q.degree < n := by
    refine Finset.sum_induction _ (fun p : L.B[X] => p.degree < n) ?_ (by simp) ?_
    · exact fun _ _ ha hb => (degree_add_le ..).trans_lt (max_lt ha hb)
    · intro i hi
      exact (degree_C_mul_X_pow_le ..).trans_lt (by exact_mod_cast Finset.mem_range.mp hi)
  obtain ⟨y, hy⟩ := L.root _ (monic_X_pow_add hq) (by
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
    exact_mod_cast hn)
  exact ⟨y, by simpa [q, eval_finsetSum] using hy⟩

theorem nth_root {n : ℕ} (hn : 0 < n) (b : L.B) : ∃ y, y ^ n = b := by
  cases subsingleton_or_nontrivial L.B
  · exact ⟨0, Subsingleton.elim ..⟩
  obtain ⟨y, hy⟩ := L.root _ (monic_X_pow_sub_C b hn.ne') (by
    rw [degree_X_pow_sub_C hn]
    exact_mod_cast hn)
  exact ⟨y, by simpa [sub_eq_zero] using hy⟩

end algebra

variable {p : ℕ} [Fact p.Prime] {S : Set (Cp p)} {T : Tower (Cp p) S} (L : T.Cover)

public theorem lift (b : L.B) :
    ∃ u : T.X → Tilt p (Cp p), T.TiltFn u ∧ (∀ x, (u x).sharp = L.eval x b) ∧
      (IsUnit b → T.TiltFn u⁻¹) := by
  have hp := (Fact.out : p.Prime).pos
  choose r hr using L.nth_root hp
  let q (n : ℕ) := r^[n] b
  have hq (n) : q (n+1) ^ p = q n := by simp [q, Function.iterate_succ_apply', hr]
  let u x : Tilt p (Cp p) := ⟨fun n => L.eval x (q n), fun n => by rw [← map_pow, hq]⟩
  refine ⟨u, fun n => L.mem (q n), fun _ => rfl, fun hb n => ?_⟩
  have h : IsUnit (q n) := by
    induction n with
    | zero => exact hb
    | succ n ih => rwa [← isUnit_pow_iff hp.ne', hq]
  convert L.mem (h.unit⁻¹ : L.Bˣ) using 1
  ext x
  have hv : u x ≠ 0 := fun he => (hb.map (L.eval x)).ne_zero (by
    change (u x).sharp = _
    rw [he, map_zero])
  apply mul_left_cancel₀ (h.map (L.eval x)).ne_zero
  have he : L.eval x (q n) = (u x).val n := rfl
  rw [← map_mul, Pi.inv_apply, he, ← Tilt.val_mul, mul_inv_cancel₀ hv, Tilt.val_one]
  exact ((congrArg (L.eval x) h.unit.mul_inv).trans (map_one _)).symm

public theorem hasCoord (L : T.Cover) : T.Coord := by
  obtain ⟨b, hb, hb'⟩ := L.coord
  obtain ⟨u, hu, hue, hu'⟩ := L.lift b
  exact ⟨u, hu, hu' hb, fun x => (hue x).trans (hb' x)⟩

end OAI.NumberTheory.Langlands.Tower.Cover
