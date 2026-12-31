module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Continuous p-adic powers

On elements with `‖x - 1‖ < 1` in a complete ultrametric commutative ring with
`‖p‖ < 1`, exponentiation by ℕ extends continuously to ℤ_[p]. We use this
on principal units of a tilting field.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R]

private def npowAux (x : R) (n : Set.range (Nat.cast : ℕ → ℤ_[p])) : R :=
  x ^ n.property.choose

/-- Continuous exponentiation on the principal units. Only meaningful on
`‖x - 1‖ < 1` if `‖p‖ < 1`. -/
def ppow (x : R) (a : ℤ_[p]) : R :=
  Dense.extend PadicInt.denseRange_natCast (fun n ↦ x ^ n.property.choose) a

private theorem npowAux_cast (x : R) (n : ℕ) :
    npowAux x ⟨(n : ℤ_[p]), n, rfl⟩ = x ^ n := by
  unfold npowAux
  congr 1
  exact Nat.cast_injective (R := ℤ_[p]) (Exists.choose_spec
    (show ∃ m : ℕ, (m : ℤ_[p]) = n from ⟨n, rfl⟩))

variable [IsUltrametricDist R] {x y : R}
open IsUltrametricDist (norm_add_le_max)

private theorem norm_mul_bound (hx : ‖x - 1‖ ≤ 1) (z : R) : ‖x * z‖ ≤ ‖z‖ := by
  rw [show x * z = (x - 1) * z + z by ring]
  exact (norm_add_le_max _ _).trans
    (max_le ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)) le_rfl)

private theorem norm_prod_bound (hx : ‖x - 1‖ ≤ 1) (y : R) :
    ‖x * y - 1‖ ≤ max ‖x - 1‖ ‖y - 1‖ := by
  rw [show x * y - 1 = (x - 1) + x * (y - 1) by ring]
  exact (norm_add_le_max _ _).trans (max_le_max le_rfl (norm_mul_bound hx _))

private theorem norm_pow_bound (hx : ‖x - 1‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - 1‖ ≤ ‖x - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    exact (norm_prod_bound hx _).trans (max_le le_rfl ih)

/- Uniform continuity in the exponent: binomial expansion through
degree one gives a contracting bound for p-th powers. -/
private theorem norm_pow_bound' (hx : ‖x - 1‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - 1‖ ≤ max ‖(n : R)‖ ‖x - 1‖ * ‖x - 1‖ := by
  have h : ‖x ^ n - 1 - n * (x - 1)‖ ≤ ‖x - 1‖ * ‖x - 1‖ := by
    induction n with
    | zero => simpa using mul_nonneg (norm_nonneg _) (norm_nonneg _)
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, show x ^ n * x - 1 - (n + 1) * (x - 1) =
            (x ^ n - 1 - n * (x - 1)) + (x ^ n - 1) * (x - 1) by ring]
      exact (norm_add_le_max _ _).trans (max_le ih ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_pow_bound hx _) (norm_nonneg _))))
  rw [← sub_add_cancel (x ^ n - 1) (n * (x - 1))]
  exact (norm_add_le_max _ _).trans (max_le
    (h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))))

private theorem dist_npows_bound (hx : ‖x - 1‖ ≤ 1) (m n k : ℕ)
    (h : dist (n : ℤ_[p]) (m : ℤ_[p]) ≤ (p : ℝ) ^ (-(k : ℤ))) :
    dist (x ^ n) (x ^ m) ≤ max ‖(p : R)‖ ‖x - 1‖ ^ k := by
  have hkp : ‖x ^ (p ^ k) - 1‖ ≤ max ‖(p : R)‖ ‖x - 1‖ ^ k := by
    clear h
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ, pow_mul, pow_succ']
      have he := norm_pow_bound hx (p ^ k)
      exact (norm_pow_bound' (he.trans hx) _).trans
        (mul_le_mul (max_le_max le_rfl he) ih (norm_nonneg _)
          ((norm_nonneg _).trans (le_max_left ..)))
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]
    exact this n m (by rwa [dist_comm]) (le_of_not_ge hmn)
  rw [dist_eq_norm, ← Nat.cast_sub hmn] at h
  have hd : p ^ k ∣ n - m := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_pow, ← PadicInt.norm_int_le_pow_iff_dvd]
    simpa only [Int.cast_natCast] using h
  obtain ⟨d, hd⟩ := hd
  rw [← Nat.add_sub_of_le hmn, hd, pow_add, pow_mul, dist_eq_norm,
    ← mul_sub_one]
  exact (norm_mul_bound ((norm_pow_bound hx m).trans hx) _).trans
    ((norm_pow_bound ((norm_pow_bound hx _).trans hx) _).trans hkp)

private theorem npow_uniformContinuous (hp : ‖(p : R)‖ < 1) (hx : ‖x - 1‖ < 1) :
    UniformContinuous (npowAux (p := p) x) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (max_lt hp hx)
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨(p : ℝ) ^ (-(k : ℤ)), zpow_pos (Nat.cast_pos.mpr hpos) _, ?_⟩
  rintro ⟨_, m, rfl⟩ ⟨_, n, rfl⟩ h
  rw [npowAux_cast, npowAux_cast]
  exact (dist_npows_bound hx.le _ _ k h.le).trans_lt hk

theorem ppow_natCast (hp : ‖(p : R)‖ < 1) (hx : ‖x - 1‖ < 1) (n : ℕ) :
    ppow x (n : ℤ_[p]) = x ^ n :=
  (Dense.extend_eq PadicInt.denseRange_natCast (npow_uniformContinuous hp hx).continuous
    ⟨_, n, rfl⟩).trans (npowAux_cast ..)

theorem ppow_zero (hp : ‖(p : R)‖ < 1) (hx : ‖x - 1‖ < 1) : ppow x (0 : ℤ_[p]) = 1 := by
  simpa using ppow_natCast hp hx 0

theorem ppow_one (hp : ‖(p : R)‖ < 1) (hx : ‖x - 1‖ < 1) : ppow x (1 : ℤ_[p]) = x := by
  simpa using ppow_natCast hp hx 1

variable [CompleteSpace R]

theorem continuous_ppow (hp : ‖(p : R)‖ < 1) (hx : ‖x - 1‖ < 1) :
    Continuous (ppow x : ℤ_[p] → R) :=
  (Dense.uniformContinuous_extend PadicInt.denseRange_natCast
    (npow_uniformContinuous hp hx)).continuous

theorem one_ppow (hp : ‖(p : R)‖ < 1) (a : ℤ_[p]) : ppow (1 : R) a = 1 := by
  have h : ‖(1 : R) - 1‖ < 1 := by simp
  exact PadicInt.denseRange_natCast.induction_on a
    (isClosed_eq (continuous_ppow hp h) continuous_const)
    fun n ↦ by rw [ppow_natCast hp h, one_pow]

theorem dist_ppow_le (hp : ‖(p : R)‖ < 1) (hx : ‖x - 1‖ < 1)
    (hy : ‖y - 1‖ < 1) (a : ℤ_[p]) :
    dist (ppow x a) (ppow y a) ≤ dist x y := by
  refine PadicInt.denseRange_natCast.induction_on a
    (isClosed_le ((continuous_ppow hp hx).dist (continuous_ppow hp hy)) continuous_const) ?_
  intro n
  rw [ppow_natCast hp hx, ppow_natCast hp hy]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    refine (dist_triangle_max _ (x * y ^ n) _).trans (max_le ?_ ?_)
    · rw [dist_eq_norm, ← mul_sub]
      exact (norm_mul_bound hx.le _).trans (by rwa [← dist_eq_norm])
    · rw [dist_eq_norm, ← sub_mul, mul_comm, dist_eq_norm]
      exact norm_mul_bound ((norm_pow_bound hy.le _).trans hy.le) _

theorem norm_ppow_sub_one_le (hp : ‖(p : R)‖ < 1) (hx : ‖x - 1‖ < 1)
    (a : ℤ_[p]) : ‖ppow x a - 1‖ ≤ ‖x - 1‖ := by
  simpa only [dist_eq_norm, one_ppow hp] using
    dist_ppow_le hp hx (y := 1) (by simp) a

theorem norm_ppow_sub_one_lt (hp : ‖(p : R)‖ < 1) (hx : ‖x - 1‖ < 1)
    (a : ℤ_[p]) : ‖ppow x a - 1‖ < 1 := (norm_ppow_sub_one_le hp hx a).trans_lt hx

theorem ppow_add (hp : ‖(p : R)‖ < 1) (hx : ‖x - 1‖ < 1) (a b : ℤ_[p]) :
    ppow x (a + b) = ppow x a * ppow x b := by
  have hc := continuous_ppow hp hx
  refine (PadicInt.denseRange_natCast.prodMap PadicInt.denseRange_natCast).induction_on
    (p := fun c ↦ ppow x (c.1 + c.2) = ppow x c.1 * ppow x c.2) (a, b)
    (isClosed_eq (hc.comp (continuous_fst.add continuous_snd))
      ((hc.comp continuous_fst).mul (hc.comp continuous_snd))) ?_
  rintro ⟨m, n⟩
  change ppow x ((m : ℤ_[p]) + (n : ℤ_[p])) = ppow x (m : ℤ_[p]) * ppow x (n : ℤ_[p])
  rw [← Nat.cast_add, ppow_natCast hp hx, ppow_natCast hp hx, ppow_natCast hp hx, pow_add]

theorem mul_ppow (hp : ‖(p : R)‖ < 1) (hx : ‖x - 1‖ < 1)
    (hy : ‖y - 1‖ < 1) (a : ℤ_[p]) :
    ppow (x * y) a = ppow x a * ppow y a := by
  have hxy := (norm_prod_bound hx.le y).trans_lt (max_lt hx hy)
  refine PadicInt.denseRange_natCast.induction_on a
    (isClosed_eq (continuous_ppow hp hxy)
      ((continuous_ppow hp hx).mul (continuous_ppow hp hy))) ?_
  intro n
  rw [ppow_natCast hp hxy, ppow_natCast hp hx, ppow_natCast hp hy, mul_pow]

theorem ppow_mul (hp : ‖(p : R)‖ < 1) (hx : ‖x - 1‖ < 1) (a b : ℤ_[p]) :
    ppow x (a * b) = ppow (ppow x a) b := by
  refine PadicInt.denseRange_natCast.induction_on b
    (isClosed_eq ((continuous_ppow hp hx).comp (continuous_const.mul continuous_id'))
      (continuous_ppow hp (norm_ppow_sub_one_lt hp hx a))) ?_
  intro n
  rw [ppow_natCast hp (norm_ppow_sub_one_lt hp hx a)]
  induction n with
  | zero => simp only [Nat.cast_zero, mul_zero, ppow_zero hp hx, pow_zero]
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ppow_add hp hx, ih, pow_succ]

theorem dist_ppow_unit (hp : ‖(p : R)‖ < 1) (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1)
    {a : ℤ_[p]} (ha : IsUnit a) :
    dist (ppow x a) (ppow y a) = dist x y := by
  apply le_antisymm (dist_ppow_le hp hx hy a)
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp ha
  have h := dist_ppow_le hp (norm_ppow_sub_one_lt hp hx a) (norm_ppow_sub_one_lt hp hy a) b
  rwa [← ppow_mul hp hx, ← ppow_mul hp hy, hb, ppow_one hp hx, ppow_one hp hy] at h

theorem tendsto_ppow {ι : Type*} {l : Filter ι} {f : ι → R} {g : ι → ℤ_[p]} {a : ℤ_[p]}
    (hp : ‖(p : R)‖ < 1) (hx : ‖x - 1‖ < 1) (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 a)) :
    Tendsto (fun i ↦ ppow (f i) (g i)) l (𝓝 (ppow x a)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfg := ((continuous_ppow hp hx).tendsto a).comp hg
  filter_upwards [((hf.sub_const 1).norm).eventually (gt_mem_nhds hx),
    Metric.tendsto_nhds.mp hf ε hε, Metric.tendsto_nhds.mp hfg ε hε] with i hi hi' hi''
  exact (dist_triangle_max _ (ppow x (g i)) _).trans_lt
    (max_lt ((dist_ppow_le hp hi hx (g i)).trans_lt hi') hi'')

end OAI.NumberTheory.Langlands
