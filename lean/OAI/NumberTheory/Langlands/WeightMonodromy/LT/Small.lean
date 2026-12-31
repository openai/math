module

public import OAI.ArithmeticGeometry.Langlands.Codec.Digits
public import OAI.ArithmeticGeometry.Langlands.Word.Red
public import Mathlib.NumberTheory.NumberField.House

import OAI.ArithmeticGeometry.Langlands.Packing

/-!
# Global smallness and local collisions

All bounds in log units.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

open NumberField

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n : ℕ}

/-- The local value has global denominator and numerator within budgets. -/
def Cheap (c : Codec E K) (x : K) (den num : ℝ) : Prop :=
  ∃ (m : ℕ) (e : 𝓞 E), 0 < m ∧ m ≤ Real.exp den ∧
    house (e : E) ≤ Real.exp num ∧ m * x = c.emb e

/-- The residue admits such a lift. -/
def CheapWord (c : Codec E K) (x : Word K n) (den num : ℝ) : Prop :=
  ∃ t, Word.Red t x ∧ Cheap c t den num

/-- Residue-level collision: a small denominator (global integer, not
necessarily rational) multiplies the value to a small residue. -/
def Collision (c : Codec E K) (x : Word K n) (den num : ℝ) : Prop :=
  ∃ d e : 𝓞 E, d ≠ 0 ∧ house (d : E) ≤ Real.exp den ∧
    house (e : E) ≤ Real.exp num ∧ x * c.red n d = c.red n e



open Filter Word Real

variable {c : Codec E K} {d d' e e' : ℝ} {x : K} {w : Word K n}

lemma Cheap.mono (h : Cheap c x d e) (hd : d ≤ d') (he : e ≤ e') :
    Cheap c x d' e' := by
  obtain ⟨m, z, hm, dm, dz, eq⟩ := h
  exact ⟨m, z, hm, dm.trans (exp_le_exp.mpr hd), dz.trans (exp_le_exp.mpr he), eq⟩

lemma CheapWord.mono (h : CheapWord c w d e) (hd : d ≤ d') (he : e ≤ e') :
    CheapWord c w d' e' := by
  obtain ⟨t, r, b⟩ := h
  exact ⟨t, r, b.mono hd he⟩

lemma Collision.mono (h : Collision c w d e) (hd : d ≤ d') (he : e ≤ e') :
    Collision c w d' e' := by
  obtain ⟨m, z, hm, dm, dz, eq⟩ := h
  exact ⟨m, z, hm, dm.trans (exp_le_exp.mpr hd), dz.trans (exp_le_exp.mpr he), eq⟩

/-- Fraction of bounded house. -/
structure Pair (E : Type) [Field E] [NumberField E] (d e : ℝ) where
  num : 𝓞 E
  den : 𝓞 E
  ne : den ≠ 0
  small : house (den : E) ≤ exp d
  bound : house (num : E) ≤ exp e

namespace Pair

variable (p : Pair E d e)

noncomputable def value : E := p.num / p.den

lemma den_ne : (p.den : E) ≠ 0 := by exact_mod_cast p.ne

lemma mul_den : p.value * p.den = p.num := div_mul_cancel₀ _ p.den_ne

variable (c w)

/-- Fraction works as collision. -/
def Fits : Prop := w * c.red n p.den = c.red n p.num

variable {c w}

private theorem cred (z : 𝓞 E) : Red (c.emb z) (c.red n z) := red_mk (c.int z)

lemma fits_of_exact (hw : Red (c.emb p.value) w) : p.Fits c w := by
  have r := hw.mul (cred (c := c) p.den)
  rw [← map_mul, p.mul_den] at r
  exact r.unique (cred _)

variable {p}

lemma Fits.smaller {m : ℕ} (h : p.Fits c (red n x)) (hm : m ≤ n) :
    p.Fits c (red m x) := by
  unfold Fits at h ⊢
  simpa only [map_mul, Word.reduce_red, Codec.reduce_red] using congrArg (reduce hm) h

private lemma prod {x y : E} (h : house x ≤ exp d) (hy : house y ≤ exp e) :
    house (x*y) ≤ exp (d+e) := by
  rw [exp_add]
  exact (house_mul_le ..).trans <| mul_le_mul h hy (house_nonneg _) (exp_pos _).le

/-- Two colliding pairs give the same ratio if spacing permits. -/
lemma Fits.unique {q : Pair E d' e'}
    (h : p.Fits c w) (hq : q.Fits c w)
    (hs : 1 + max (e + d') (e' + d) ≤ n * log c.base) :
    p.value = q.value := by
  let z := p.num * q.den - q.num * p.den
  have red_z : c.red n z = 0 := by
    rw [show z = _ from rfl, map_sub, map_mul, map_mul, ← h, ← hq]
    ring
  have bound : house (z : E) < c.base ^ n := by
    dsimp only [z]; push_cast
    let u := max (e+d') (e'+d)
    calc
      _ ≤ exp u + exp u := by
        rw [sub_eq_add_neg]
        apply (house_add_le ..).trans
        rw [show ∀ x : E, house (-x) = house x by simp [house]]
        exact add_le_add
          ((prod p.bound q.small).trans (exp_le_exp.mpr (le_max_left ..)))
          ((prod q.bound p.small).trans (exp_le_exp.mpr (le_max_right ..)))
      _ < exp (1 + u) := by
        rw [← two_mul, exp_add]
        exact mul_lt_mul_of_pos_right (by linarith [add_one_lt_exp (show (1:ℝ) ≠ 0 by simp)]) (exp_pos _)
      _ ≤ _ := by
        simpa only [exp_nat_mul, exp_log c.base_pos] using exp_le_exp.mpr hs
  rw [value, value, div_eq_div_iff p.den_ne q.den_ne]
  exact_mod_cast sub_eq_zero.mp
    (show z = 0 from by_contra fun nz => bound.not_ge (c.spacing red_z nz))

local notation "ℓ" => ((resChar K : ℕ) : ℝ)

lemma Fits.close (h : p.Fits c (red (n+n) x)) (hx : ‖x‖ ≤ 1)
    (hd : d < n * log c.base) :
    ‖x - c.emb p.value‖ ≤ (ℓ ^ n)⁻¹ := by
  have hl : 0 < ℓ := by exact_mod_cast (resChar K).prop.pos
  have lower : (ℓ ^ n)⁻¹ ≤ ‖c.emb p.den‖ := by
    by_contra! ha
    have low := c.spacing ((c.red_eq_zero _).mpr ha.le) p.ne
    apply (low.trans p.small).not_gt
    simpa only [exp_nat_mul, exp_log c.base_pos] using exp_lt_exp.mpr hd
  suffices ‖x - c.emb p.value‖ * ‖c.emb p.den‖ ≤ (ℓ ^ (n+n))⁻¹ by
    rw [pow_add, mul_inv] at this
    exact le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left lower (norm_nonneg _)).trans this) (by positivity)
  rw [← norm_mul, sub_mul, ← map_mul, p.mul_den]
  exact (((red_self hx).mul (cred _)).eq_iff (cred _)).mp h

end Pair

lemma Collision.exists_pair (h : Collision c w d e) :
    ∃ p : Pair E d e, p.Fits c w := by
  obtain ⟨m, z, hm, dm, dz, eq⟩ := h
  exact ⟨⟨z, m, hm, dm, dz⟩, eq⟩

/-- Collisions all along the depth ray force exact E-rationality. -/
theorem mem_range_of_collisions (hx : ‖x‖ ≤ 1)
    (h : ∀ᶠ n : ℕ in atTop,
      Collision c (red (n+n) x) (n * log c.base / 2) (n * log c.base / 2)) :
    ∃ z, c.emb z = x := by
  let a := log c.base
  have ha : 0 < a := log_pos c.one_lt_base
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| h.and <| (tendsto_natCast_atTop_atTop (R := ℝ)
    |>.atTop_mul_const ha).eventually (eventually_ge_atTop (1+a))
  choose p hp using fun n hn => (hN n hn).1.exists_pair
  let z := (p N le_rfl).value
  refine ⟨z, ?_⟩
  have fixed (n) (hn : N ≤ n) : (p n hn).value = z := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih]
      symm
      apply (hp n hn).unique ((hp _ _).smaller (by omega))
      rw [add_comm (_ * _ / _) (_ / _), max_self]
      push_cast
      linarith [(hN n hn).2]
  symm
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have hl : (1 : ℝ) < (resChar K).val := by exact_mod_cast (resChar K).prop.one_lt
  refine ge_of_tendsto (tendsto_pow_atTop_atTop_of_one_lt hl).inv_tendsto_atTop ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← fixed n hn]
  exact (hp n hn).close hx (by linarith [(hN n hn).2])

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
