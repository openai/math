module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A Jordan identity

There is an explicit positive `bound d` such that in any finite subgroup
of the degree `d` complex general linear group, the `bound d`-th powers pairwise commute.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Jordan

/-- A non-optimal bound for Jordan's theorem. -/
@[expose] public def bound (d : ℕ) : ℕ := (5 ^ ((2 * d) ^ 2)).factorial

public theorem bound_pos (d : ℕ) : 0 < bound d := Nat.factorial_pos _

noncomputable section

variable {G A : Type*} [Group G] [NormedRing A] (ρ : G →* A) (hr : ∀ g, ‖ρ g‖ ≤ 1)

/-!
Proof: Use an operator norm invariant by the finite group, so the images
have norm ≤ 1. Two elements near identity commute:

* Commutators are even closer to identity. Fix small a; if it fails
  to commute with some small element, take c a smallest counterexample.
  Then [a,c] commutes with a.
* Hence powers [a,c]^k = [a^k,c] are also close to identity (since c is).
  But no nonidentity element can stay small upon powering:
  squaring increases small positive distance to identity.

A small positive power always lands near identity by a packing bound.
Take the factorial to deduce our identity for arbitrary group elements.
-/
open scoped commutatorElement
include hr

private theorem norm_mul_right (x : A) (g : G) : ‖x * ρ g‖ = ‖x‖ := by
  have aux (x : A) (g : G) : ‖x * ρ g‖ ≤ ‖x‖ :=
    (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg x) (hr g))
  refine le_antisymm (aux x g) ?_
  simpa [mul_assoc, ← map_mul] using aux (x * ρ g) g⁻¹

omit hr in
private theorem basic (a b : G) : ρ ⁅a, b⁆ * (ρ b * ρ a) = ρ a * ρ b := by
  simp [← map_mul, commutatorElement_def, mul_assoc]

private theorem comm_length (a b : G) :
    ‖ρ ⁅a, b⁆ - 1‖ = ‖ρ a * (ρ b - 1) - (ρ b - 1) * ρ a‖ := by
  rw [← norm_mul_right ρ hr (ρ ⁅a, b⁆ - 1) (b * a), map_mul, sub_mul, basic, one_mul,
    mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_right]

private theorem coarse (a b : G) :
    ‖ρ ⁅a, b⁆ - 1‖ ≤ 2 * ‖ρ b - 1‖ := by
  rw [comm_length ρ hr, two_mul]
  exact (norm_sub_le ..).trans (add_le_add ((norm_mul_le ..).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hr a))) (norm_mul_right ρ hr ..).le)

private theorem fine (a b : G) :
    ‖ρ ⁅a, b⁆ - 1‖ ≤ (2 * ‖ρ a - 1‖) * ‖ρ b - 1‖ := by
  rw [comm_length ρ hr, ← sub_sub_sub_cancel_right _ _ (ρ b - 1)]
  have h : ∀ x : A, ‖ρ a * x - x - (x * ρ a - x)‖ ≤ (2 * ‖ρ a - 1‖) * ‖x‖ := by
    intro x
    rw [← sub_one_mul, ← mul_sub_one, mul_assoc, two_mul]
    exact (norm_sub_le ..).trans (add_le_add (norm_mul_le ..)
      ((norm_mul_le ..).trans_eq (mul_comm ..)))
  exact h _

variable [NormedSpace ℝ A] [Finite G]

omit hr in
private theorem no_small (g : G) (h : ∀ n : ℕ, ‖ρ (g ^ n) - 1‖ < 1) : ρ g = 1 := by
  obtain ⟨_, ⟨n, rfl⟩, hm⟩ := Set.exists_max_image (Set.range (fun n : ℕ => g ^ n))
    (fun x => ‖ρ x - 1‖) (Set.toFinite _) (Set.range_nonempty _)
  by_contra hn
  let x := ρ (g ^ n)
  have hp : 0 < ‖x - 1‖ := (norm_sub_pos_iff.mpr hn).trans_le (hm g ⟨1, pow_one g⟩)
  have hu : ‖x * x - 1‖ ≤ ‖x - 1‖ := by
    simpa [x, pow_add] using hm (g ^ (n + n)) ⟨n + n, rfl⟩

  suffices 2 * ‖x - 1‖ < ‖x - 1‖ + ‖x - 1‖ by linarith
  have e : (2 : ℝ) • (x - 1) = (x * x - 1) - (x - 1) * (x - 1) := by
    rw [two_smul, sub_one_mul, mul_sub_one]
    abel
  rw [← Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), ← norm_smul, e]
  exact (norm_sub_le ..).trans_lt (add_lt_add_of_le_of_lt hu ((norm_mul_le ..).trans_lt
    (mul_lt_of_lt_one_left hp (h n))))

private theorem close_commute {a b : G}
    (ha : 2*‖ρ a - 1‖ < 1) (hb : 2*‖ρ b - 1‖ < 1) :
    Commute (ρ a) (ρ b) := by
  by_contra hn
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image {x | ¬ Commute (ρ a) (ρ x)}
    (fun x => ‖ρ x - 1‖) (Set.toFinite _) ⟨b, hn⟩
  change ¬ Commute (ρ a) (ρ c) at hc
  have hc' : 2*‖ρ c - 1‖ < 1 :=
    (mul_le_mul_of_nonneg_left (hmin b hn) (by norm_num)).trans_lt hb
  have hp : 0 < ‖ρ c - 1‖ := norm_sub_pos_iff.mpr (fun e => hc (by rw [e]; exact .one_right _))
  have hm : Commute (ρ a) (ρ ⁅a, c⁆) := by
    by_contra h
    exact ((fine ρ hr a c).trans_lt (mul_lt_of_lt_one_left hp ha)).not_ge (hmin _ h)
  suffices ρ ⁅a, c⁆ = 1 by
    apply hc
    simpa [Commute, SemiconjBy, this] using (basic ρ a c).symm
  apply no_small
  intro n
  have e : ρ ⁅a ^ n, c⁆ = (ρ ⁅a, c⁆) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', commutatorElement_mul_left_eq_conj_mul, map_mul, map_mul, map_mul, ih,
        (hm.pow_right n).eq, mul_assoc _ (ρ a), ← map_mul, mul_inv_cancel, map_one, mul_one,
        pow_succ]
  rw [map_pow, ← e]
  exact (coarse ρ hr ..).trans_lt hc'

variable [FiniteDimensional ℝ A] (D : ℕ) (hd : Module.finrank ℝ A ≤ D)
include hd

omit [Finite G] in
private theorem close_pow (g : G) :
    ∃ n, n ∣ (5 ^ D : ℕ).factorial ∧ 2*‖ρ (g ^ n) - 1‖ < 1 := by
  classical
  let N := 5 ^ D
  let f (i : Fin (N + 1)) := (2 : ℝ) • ρ (g ^ i.val)
  have norm2 (x:A) : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by rw [norm_smul]; norm_num
  by_contra! hn
  have sep (i j) (h : i ≠ j) : 1 ≤ ‖f i - f j‖ := by
    wlog le : j < i generalizing i j
    · rw [norm_sub_rev]
      exact this j i h.symm (by omega)
    have e : g ^ i.val = g ^ (i.val - j.val) * g ^ j.val := by
      rw [← pow_add, Nat.sub_add_cancel (Fin.le_def.mp le.le)]
    unfold f
    rw [← smul_sub, norm2, e, map_mul, ← sub_one_mul, norm_mul_right ρ hr]
    exact hn _ (Nat.dvd_factorial (by omega) (show _ ≤ N by omega))
  have hi : Function.Injective f := by
    intro i j e
    by_contra h
    exact not_le_of_gt zero_lt_one (by simpa [e] using sep i j h)
  have hb : (Finset.univ.image f).card ≤ N := by
    refine (Besicovitch.card_le_of_separated _ ?_ ?_).trans (Nat.pow_le_pow_right (by decide) hd)
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      unfold f
      rw [norm2]
      exact mul_le_of_le_one_right (by norm_num) (hr _)
    · intro x hx y hy h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact sep i j (ne_of_apply_ne _ h)
  simp [Finset.card_image_of_injective _ hi] at hb

private theorem pow_commute_aux (x y : G) :
    Commute (ρ (x ^ (5 ^ D : ℕ).factorial)) (ρ (y ^ (5 ^ D : ℕ).factorial)) := by
  obtain ⟨n, ⟨a, ha⟩, hn⟩ := close_pow ρ hr D hd x
  obtain ⟨m, ⟨b, hb⟩, hm⟩ := close_pow ρ hr D hd y
  nth_rw 1 [ha]
  rw [hb, pow_mul, pow_mul, map_pow, map_pow _ (y ^ m)]
  exact ((close_commute ρ hr hn hm).pow_left a).pow_right b

omit hr hd

private theorem pow_commute_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (r : G →* Module.End ℝ V)
    (d : ℕ) (hdim : Module.finrank ℝ V ≤ 2 * d) (x y : G) :
    Commute (r (x ^ bound d)) (r (y ^ bound d)) := by
  let e := (Module.finBasis ℝ V).equivFun
  let f := LinearMap.pi (fun g => e.toLinearMap.comp (r g))
  have hi : Function.Injective f := by
    intro u v h
    have : e (r 1 u) = e (r 1 v) := congrFun h 1
    simpa using e.injective this
  let := Fintype.ofFinite G
  let := NormedAddCommGroup.induced _ _ f hi
  let := NormedSpace.induced ℝ _ _ f
  let l : Module.End ℝ V ≃ₗ[ℝ] (V →L[ℝ] V) := LinearMap.toContinuousLinearMap
  let s : G →* (V →L[ℝ] V) := {
    toFun g := l (r g)
    map_one' := by rw [map_one]; rfl
    map_mul' := fun g h => by rw [map_mul]; rfl
  }
  have hs (g) : ‖s g‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    change ‖f (r g v)‖ ≤ ‖f v‖
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun h => ?_
    change ‖e ((r h * r g) v)‖ ≤ _
    rw [← map_mul]
    exact norm_le_pi_norm (f v) (h * g)

  apply l.injective
  exact pow_commute_aux s hs ((2 * d) ^ 2) (by
    rw [← l.finrank_eq]
    change Module.finrank ℝ (V →ₗ[ℝ] V) ≤ _
    rw [Module.finrank_linearMap, pow_two]
    exact Nat.mul_le_mul hdim hdim) x y

public theorem pow_commute_complex {n : Type*} [Fintype n] [DecidableEq n]
    (r : G →* Matrix n n ℂ) (d : ℕ) (hdim : Fintype.card n ≤ d) (x y : G) :
    Commute (r (x ^ bound d)) (r (y ^ bound d)) := by
  let e := Matrix.toLinAlgEquiv' (n := n) (R := ℂ)
  let s : G →* Module.End ℝ (n → ℂ) := {
    toFun g := (e (r g)).restrictScalars ℝ
    map_one' := by rw [map_one, map_one]; rfl
    map_mul' := fun g h => by rw [map_mul, map_mul]; rfl
  }
  apply e.injective
  rw [map_mul, map_mul]
  apply LinearMap.restrictScalars_injective ℝ
  exact pow_commute_linear s d (by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex,
      Module.finrank_fintype_fun_eq_card]
    exact Nat.mul_le_mul_left _ hdim) x y

end
end OAI.NumberTheory.Transcendence.MumfordTate.J.Jordan
