module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Planar deviation

An approximation lemma used in our variant of §B.2 of paper 1. Given two
possibly disagreeing values of a putative rational (in the p-adic integers,
respectively in ℂ), we find tiny pairs of rationals congruent to that slope
vertically, but archimedeanly transverse. The affine-normalized lattice
is large enough that two consecutive pigeonhole points must be identified
if too parallel; indefinite identification forces a rational slope.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B.Deviation

open Filter

variable {p : ℕ} [hp : Fact p.Prime]

/-- Product formula, in a coarse level formulation. -/
lemma level_le {m : ℕ} {x : ℤ} (hne : x ≠ 0) (h : (x : ZMod m) = 0) :
    (m : ℝ) ≤ ‖(x : ℂ)‖ := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have := Int.le_of_dvd (abs_pos.mpr hne) (show (m : ℤ) ∣ |x| by simpa)
  simpa using (Int.cast_le.mpr this : (_ : ℝ) ≤ _)

lemma norm_level (m : ℕ) (z : ℤ_[p]) :
    ‖(z : ℚ_[p])‖ ≤ ((p : ℝ)^m)⁻¹ ↔ PadicInt.toZModPow m z = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  simp

lemma level_xy (m : ℕ) (x y : ℤ) (c : ℤ_[p]) :
    ‖(y : ℚ_[p]) - (x : ℚ_[p]) * c‖ ≤ ((p : ℝ)^m)⁻¹ ↔
      (y : ZMod (p^m)) = (x : ZMod (p^m)) * PadicInt.toZModPow m c := by
  simpa [sub_eq_zero] using norm_level m ((y:ℤ_[p]) - (x:ℤ_[p])*c)

structure Small (c : ℤ_[p]) (n : ℕ) where
  x : ℤ
  y : ℤ
  ne : x ≠ 0
  level : ‖(y : ℚ_[p]) - (x : ℚ_[p]) * c‖ ≤ ((p : ℝ)^(n+n))⁻¹
  small_x : ‖(x : ℂ)‖ ≤ (p : ℝ)^n
  small_y : ‖(y : ℂ)‖ ≤ (p : ℝ)^n

lemma small (c : ℤ_[p]) (n : ℕ) : Nonempty (Small c n) := by
  have hp' := hp.out.pos
  obtain ⟨⟨i,j⟩, ⟨i',j'⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun ij : Fin (p^n+1) × Fin (p^n) => (ij.2.val : ZMod (p^(n+n))) -
      (ij.1.val : ZMod (p^(n+n))) * PadicInt.toZModPow (n+n) c)
    (by simp [pow_add, add_mul, hp'])
  dsimp at he
  let x := (i.val : ℤ) - i'.val
  let y := (j.val : ℤ) - j'.val
  have hc : (y : ZMod (p^(n+n))) = (x : ZMod (p^(n+n))) * PadicInt.toZModPow (n+n) c := by
    simp only [x,y,Int.cast_sub,Int.cast_natCast,sub_mul]
    exact sub_eq_sub_iff_sub_eq_sub.mp he
  have hy : ‖(y : ℂ)‖ < (p : ℝ)^n := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |y| < (p^n:ℕ) by rw [abs_lt]; omega)
  refine ⟨x, y, ?_, (level_xy ..).mpr hc, ?_, hy.le⟩
  · intro hx
    rw [hx, Int.cast_zero, zero_mul] at hc
    have hy0 : y = 0 := by
      by_contra h
      have := (level_le h hc).trans_lt hy
      rw [Nat.cast_pow] at this
      exact this.not_ge (pow_le_pow_right₀ (by exact_mod_cast hp') (by omega))
    exact hne (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))
  · rw [Complex.norm_intCast]
    exact_mod_cast (show |x| ≤ (p^n:ℕ) by rw [abs_le]; omega)

namespace Small

variable {c : ℤ_[p]} {n : ℕ}

@[expose] def slope (u : Small c n) : ℚ := u.y / (u.x : ℚ)

lemma slope_mul (u : Small c n) : u.slope * (u.x : ℚ) = u.y :=
  div_mul_cancel₀ _ (by exact_mod_cast u.ne)

lemma close (u : Small c n) :
    dist (u.slope : ℚ_[p]) (c : ℚ_[p]) ≤ (p:ℝ) / (p:ℝ)^n := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := lt_trans zero_lt_one hp'
  have hx : ((p : ℝ)^(n+1))⁻¹ < ‖(u.x : ℚ_[p])‖ := by
    by_contra! h
    have hj : (u.x : ZMod (p^(n+1))) = 0 := by
      simpa using ((norm_level (n+1) (u.x : ℤ_[p])).mp (by simpa))
    have := (level_le u.ne hj).trans u.small_x
    rw [Nat.cast_pow] at this
    exact this.not_gt (pow_lt_pow_right₀ hp' (by omega))
  rw [dist_eq_norm]
  apply le_of_mul_le_mul_right _ (show 0 < ((p : ℝ)^(n+1))⁻¹ by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)) ?_
  rw [← norm_mul, sub_mul, show (u.slope : ℚ_[p]) * u.x = u.y by exact_mod_cast u.slope_mul,
    mul_comm (c:ℚ_[p])]
  exact u.level.trans (by rw [pow_succ, pow_add]; field_simp; exact le_rfl)

lemma separate (u : Small c n) (v : Small c (n+1)) (h : u.slope ≠ v.slope) :
    (p:ℝ)⁻¹ ≤ dist (u.slope : ℂ) v.slope := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := lt_trans zero_lt_one hp'
  let d := u.y * v.x - v.y * u.x
  have hd : d ≠ 0 := by
    intro he
    exact h ((div_eq_div_iff (by exact_mod_cast u.ne) (by exact_mod_cast v.ne)).mpr
      (by exact_mod_cast (sub_eq_zero.mp he)))
  have hz : (d : ZMod (p^(n+n))) = 0 := by
    have hv := v.level.trans <| (inv_le_inv₀ (by positivity) (by positivity)).mpr <|
      pow_le_pow_right₀ hp'.le (show n+n ≤ _ by omega)
    rw [show (d : ZMod (p^(n+n))) = (u.y : ZMod _) * (v.x : ZMod _) -
        (v.y : ZMod _) * (u.x : ZMod _) by simp [d],
      (level_xy ..).mp u.level, (level_xy ..).mp hv]
    ring
  have he : ((u.slope:ℂ) - v.slope) * (u.x * v.x : ℂ) = d := by
    simp only [d, slope]
    push_cast
    have : (u.x:ℂ) ≠ 0 := by exact_mod_cast u.ne
    have : (v.x:ℂ) ≠ 0 := by exact_mod_cast v.ne
    field_simp
  have hl := level_le hd hz
  rw [Nat.cast_pow, ← he, norm_mul, norm_mul, ← dist_eq_norm] at hl
  apply le_of_mul_le_mul_right _ (show 0 < (p : ℝ)^n * (p : ℝ)^(n+1) by positivity)
  rw [show (p:ℝ)⁻¹ * ((p:ℝ)^n * (p:ℝ)^(n+1)) = (p:ℝ)^(n+n) by
    rw [pow_succ, pow_add]; field_simp]
  exact hl.trans (by gcongr; exact u.small_x; exact v.small_x)

open scoped Topology

lemma often (u : ∀ n, Small c n) (α : ℂ)
    (apart : ¬∃ q : ℚ, (q:ℚ_[p]) = c ∧ (q:ℂ) = α) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n in atTop, δ ≤ dist ((u n).slope : ℂ) α := by
  by_contra! bad
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := lt_trans zero_lt_one hp'
  obtain ⟨n, hn⟩ := eventually_atTop.mp (bad ((p:ℝ)⁻¹/2) (by positivity))
  have hconst (i) (hi : n ≤ i) : (u n).slope = (u i).slope := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      apply ih.trans
      by_contra h
      have := ((u i).separate (u (i+1)) h).trans (dist_triangle_right _ _ α)
      linarith only [this, hn i hi, hn (i+1) (by omega)]
  apply apart
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hp').const_div_atTop (p:ℝ)
  refine ⟨(u n).slope, dist_le_zero.mp (ge_of_tendsto ht ?_), ?_⟩
  · exact (eventually_ge_atTop n).mono fun i hi => by rw [hconst i hi]; exact (u i).close
  · apply dist_le_zero.mp
    by_contra! h
    obtain ⟨i, hi, h'⟩ := ((eventually_ge_atTop n).and (bad _ h)).exists
    exact h'.ne (by rw [hconst i hi])

end Small

end OAI.NumberTheory.Transcendence.MumfordTate.B.Deviation

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Filter

variable {p : ℕ} [hp : Fact p.Prime]

/-- A tiny deviation from rational comparison. Its dyadic-style denominator
will give good interpolation (after amplification); its tiny size is used
on the terminal side. The `level` estimate is for the arithmetic gauge. -/
structure Offset (c : ℤ_[p]) (α : ℂ) (D : ℝ) (m : ℕ) where
  u : ℚ
  v : ℚ
  x : ℤ
  y : ℤ
  den_u : (p:ℚ)^m * u = x
  den_v : (p:ℚ)^m * v = y
  level : ‖(v : ℚ_[p]) - u * (c : ℚ_[p])‖ ≤ 1
  tiny_u : ‖(u:ℂ)‖ ≤ Real.exp (-(m:ℝ)/4)
  tiny_v : ‖(v:ℂ)‖ ≤ Real.exp (-(m:ℝ)/4)
  trans : ‖(u:ℂ)‖ ≤ D * ‖(v:ℂ) - u * α‖
  ne : u ≠ 0

private lemma decay (p : ℕ) (hp : 2 ≤ p) (n : ℕ) {z : ℤ}
    (hz : ‖(z:ℂ)‖ ≤ (p:ℝ)^n) :
    ‖(((z:ℚ)/(p:ℚ)^(n+n):ℚ):ℂ)‖ ≤ Real.exp (-((n+n:ℕ):ℝ)/4) := by
  have h : 0 < p := by omega
  push_cast
  rw [norm_div, norm_pow, Complex.norm_natCast]
  rw [show -(n+(n:ℝ))/4 = -(n*(1/2)) by ring, Real.exp_neg,
    div_le_iff₀ (by positivity), ← div_eq_inv_mul,
    le_div_iff₀ (by positivity), Real.exp_nat_mul, pow_add]
  gcongr
  refine le_trans ?_ (show (2:ℝ) ≤ p by exact_mod_cast hp)
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem exists_offset (c : ℤ_[p]) (α : ℂ)
    (apart : ¬∃ q : ℚ, (q:ℚ_[p]) = c ∧ (q:ℂ) = α) :
    ∃ D, 0 < D ∧ ∃ᶠ m in atTop, Nonempty (Offset c α D m) := by
  let s n := Classical.choice (Deviation.small c n)
  obtain ⟨δ, hp', h⟩ := Deviation.Small.often s α apart
  refine ⟨δ⁻¹, by positivity, frequently_atTop.mpr fun i => ?_⟩
  obtain ⟨n, hn, dist⟩ := frequently_atTop.mp h i
  refine ⟨n+n, by omega, ?_⟩
  generalize s n = w at dist
  have hp0 := hp.out.pos
  have hp2 := hp.out.two_le
  refine ⟨w.x / (p:ℚ)^(n+n), w.y / (p:ℚ)^(n+n), w.x, w.y, by field_simp, by field_simp, ?_,
    decay _ hp2 _ w.small_x, decay _ hp2 _ w.small_y, ?_,
    div_ne_zero (by exact_mod_cast w.ne) (by positivity)⟩
  · push_cast
    rw [div_mul_eq_mul_div, ← sub_div, norm_div, norm_pow, Padic.norm_p, inv_pow]
    exact div_le_one_of_le₀ w.level (by positivity)
  · push_cast
    rw [le_inv_mul_iff₀ hp']
    rw [dist_eq_norm] at dist
    refine le_trans (mul_le_mul_of_nonneg_right dist (norm_nonneg _)) ?_
    rw [← norm_mul, sub_mul, ← mul_div_assoc,
      show (w.slope:ℂ) * w.x = w.y by exact_mod_cast w.slope_mul,
      mul_comm α]

end OAI.NumberTheory.Transcendence.MumfordTate.B
