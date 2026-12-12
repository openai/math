module

import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveNormal
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTimes

/-!
# Affine curve coordinates

Now assume level ≥5. We use a nowhere vanishing weak form of
weight one to normalize forms to functions on the affine curve.
Among these functions:

* p,q from E₄,E₆ normalized as cubic coefficients.
* x,y from the marked torsion coordinates.
* h from any rational cusp form.

We prove:

* The coordinates separate points modulo the stabilizer.
* At valued points, inequalities relating h to p,q as needed
  for Kuga–Sato forms.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups _root_.OAI.NumberTheory.Transcendence.MixedTate.Modular LaurentSeries
open Filter Topology
open scoped Matrix Manifold

section

variable {N : ℕ} [NeZero N]

lemma rational_torsion [Weighted] {v : Row N} (hv : v ≠ 0) (hv₁ : v 1 = 0)
    {k : ℕ} (hk : k = 2 ∨ k = 3) :
    Rational N k (torsion k v) where
  weak := weak_torsion hk hv
  fix γ hγ := by
    rw [slash_torsion hk]
    congr 1
    apply row_ext <;> simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hv₁,
      zero_mul, add_zero]
    · rw [show (red N γ).val 0 0 = 1 from congrFun hγ 0, mul_one]
    · rw [show (red N γ).val 0 1 = 0 from congrFun hγ 1, mul_zero]
  rat := by
    rw [rats_iff_auto]
    intro σ
    have e : v ᵥ* diag (cyc N σ) = v := row_ext (diag_zero _)
      (by rw [diag_one, hv₁, zero_mul])
    rw [auto_torsion σ hk hv, e]

/-! ## A weight-one form -/

def twice (N : ℕ) : Row N := ![2,0]

def xdiff (N : ℕ) : ℍ → ℂ := torsion 2 (mark N) - torsion 2 (twice N)

def frame (N : ℕ) : ℍ → ℂ := torsion 3 (mark N) / xdiff N

variable [Fact (5 ≤ N)]

omit [NeZero N] in section

private lemma small_nat (m : ℕ) (hm : m < 5) : (m : ZMod N).val = m :=
  ZMod.val_natCast_of_lt (hm.trans_le Fact.out)

lemma mark_one : (mark N 0).val = 1 := by
  simpa [mark] using small_nat (N := N) 1 (by decide)

lemma twice_two : (twice N 0).val = 2 := by
  simpa [twice] using small_nat (N := N) 2 (by decide)

private lemma nz_row {v : Row N} (m : ℕ) (hm : 0 < m) (hm' : m < 5)
    (hv : v 0 = m) : v ≠ 0 := by
  rintro rfl
  have := small_nat (N := N) m hm'
  rw [← hv, Pi.zero_apply, ZMod.val_zero] at this
  exact hm.ne this

lemma mark_ne : mark N ≠ 0 :=
  nz_row 1 (by decide) (by decide) (by simp [mark])

lemma twice_ne : twice N ≠ 0 :=
  nz_row 2 (by decide) (by decide) (by simp [twice])

end

lemma xdiff_ne (z : ℍ) : xdiff N z ≠ 0 := by
  rw [xdiff, Pi.sub_apply, Ne, sub_eq_zero, torsionX_eq mark_ne twice_ne]
  apply not_or.mpr
  constructor
  · intro h
    have := mark_one (N := N)
    rw [h, twice_two] at this
    contradiction
  · exact nz_row 3 (by decide) (by decide) (by norm_num [mark, twice])

lemma frame_ne (z : ℍ) : frame N z ≠ 0 := by
  refine div_ne_zero ?_ (xdiff_ne z)
  rw [Ne, torsionY_zero]
  exact nz_row 2 (by decide) (by decide) (by norm_num [mark])

variable [Weighted]

lemma rational_frame : Rational N 1 (frame N) :=
  (rational_torsion mark_ne rfl (.inr rfl)).div
    ((rational_torsion mark_ne rfl (.inl rfl)).sub (rational_torsion twice_ne rfl (.inl rfl)))
    xdiff_ne

lemma limit_frame : Tendsto (frame N) atImInfty (𝓝 1) := by
  obtain ⟨L, h⟩ := lambert_formula N
  have gm (z : ℍ) (k : ℕ) :
      let t := q N z
      torsion k (mark N) z =
        coord k (L.X (t^N) t (t^(N-1))) (L.Y (t^N) t (t^(N-1))) := by
    simpa [mark_one, show mark N 1 = 0 from rfl] using (h _ mark_ne z).2 k
  have gt (z : ℍ) :
      let t := q N z
      torsion 2 (twice N) z = L.X (t^N) (t^2) (t^(N-2)) := by
    simpa [coord, twice_two, show twice N 1 = 0 from rfl] using (h _ twice_ne z).2 2
  -- Cancel the common q.
  let x (t : ℂ) :=
    L.R (t^N) t + t^(N-2) * L.R (t^N) (t^(N-1)) -
    (t * L.R (t^N) (t^2) + t^(N-3) * L.R (t^N) (t^(N-2)))
  let y (t : ℂ) := L.S (t^N) t - t^(N-2) * L.S (t^N) (t^(N-1))
  have hN : 5 ≤ N := Fact.out
  have gx (z : ℍ) : xdiff N z = q N z * x (q N z) := by
    rw [xdiff, Pi.sub_apply, gm, gt]
    simp only [coord, ite_true, LambertData.X, x]
    generalize q N z = t
    rw [show N-1=N-2+1 by omega, show N-2=N-3+1 by omega]
    ring
  have gy (z : ℍ) : torsion 3 (mark N) z = q N z * y (q N z) := by
    rw [gm]
    change _ * _ - _ * _ = _
    dsimp only [y]
    rw [show N-1=N-2+1 by omega]
    ring
  have h₀ := lambertDomain_zero (u := 0) zero_ne_one
  have ht := tendsto_q_zero N
  have hp (n : ℕ) (hn : n ≠ 0) : Tendsto (fun z => q N z ^ n) atImInfty (𝓝 0) := by
    simpa [hn] using ht.pow n
  have hr {u : ℍ → ℂ} (hu : Tendsto u atImInfty (𝓝 0)) :
      Tendsto (fun z => L.R (q N z ^ N) (u z)) atImInfty (𝓝 1) := by
    have hL : L.R 0 0 = 1 := by rw [L.recur_R h₀]; norm_num
    rw [← hL]
    exact (L.analytic_R h₀).continuousAt.tendsto.comp
      ((hp N (NeZero.ne N)).prodMk_nhds hu)
  have hs {u : ℍ → ℂ} (hu : Tendsto u atImInfty (𝓝 0)) :
      Tendsto (fun z => L.S (q N z ^ N) (u z)) atImInfty (𝓝 1) := by
    have hL : L.S 0 0 = 1 := by rw [L.recur_S h₀]; norm_num
    rw [← hL]
    exact (L.analytic_S h₀).continuousAt.tendsto.comp
      ((hp N (NeZero.ne N)).prodMk_nhds hu)
  have h₁ := hp (N-1) (by omega)
  have h₂ := hp (N-2) (by omega)
  have hx : Tendsto (fun z => x (q N z)) atImInfty (𝓝 1) := by
    simpa [x] using ((hr ht).add (h₂.mul (hr h₁))).sub
      ((ht.mul (hr (hp 2 (by decide)))).add ((hp (N-3) (by omega)).mul (hr h₂)))
  have hy : Tendsto (fun z => y (q N z)) atImInfty (𝓝 1) := by
    simpa [y] using (hs ht).sub (h₂.mul (hs h₁))
  rw [← div_one (1:ℂ)]
  refine (hy.div hx one_ne_zero).congr (fun z => ?_)
  rw [frame, Pi.div_apply, Pi.div_apply, gx, gy, mul_div_mul_left _ _ (q_ne N z)]

/-! ## Normalized coordinates -/

variable {k : ℕ} {f : ℍ → ℂ}

/-- Regular function for a form. -/
def normalized (k : ℕ) (hf : Rational N k f) : Aff N :=
  ⟨f / frame N ^ k, by
    have h := hf.div (rational_frame.pow k) (fun z => pow_ne_zero _ (frame_ne z))
    rw [one_mul, sub_self] at h
    exact h⟩

lemma ev_normalized (hf : Rational N k f) (z : ℍ) :
    ev N z (normalized k hf) = f z / frame N z ^ k := rfl

variable (N)

def pAff : Aff N :=
  normalized 4 ((Rational.of_level weakE4 (overE4 _)).div
    (Rational.const (c := 12) (ofNat_mem ..)) (fun _ => by norm_num))

def qAff : Aff N :=
  normalized 6 ((Rational.of_level weakE6 (overE6 _)).neg.div
    (Rational.const (c := 216) (ofNat_mem ..)) (fun _ => by norm_num))

lemma ev_p (z : ℍ) : ev N z (pAff N) = E₄ z / 12 / frame N z ^ 4 := rfl

lemma ev_q (z : ℍ) : ev N z (qAff N) = -E₆ z / 216 / frame N z ^ 6 := rfl

def xAff : Aff N := normalized 2 (rational_torsion mark_ne rfl (.inl rfl))

def yAff : Aff N := normalized 3 (rational_torsion mark_ne rfl (.inr rfl))

lemma ev_x (z : ℍ) : ev N z (xAff N) = torsion 2 (mark N) z / frame N z ^ 2 := rfl

lemma ev_y (z : ℍ) : ev N z (yAff N) = torsion 3 (mark N) z / frame N z ^ 3 := rfl

def discrAff : Aff N := pAff N ^ 3 - 27 * qAff N ^ 2

lemma ev_discr (z : ℍ) :
    ev N z (discrAff N) = discriminant z / frame N z ^ 12 := by
  rw [discrAff, map_sub, map_pow, map_mul, map_ofNat, map_pow, ev_p, ev_q,
    discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

lemma unit_discr : IsUnit (discrAff N) :=
  unit_of_nonvanishing (fun z => by
    rw [← ev_apply, ev_discr]
    exact div_ne_zero (discriminant_ne_zero z) (pow_ne_zero _ (frame_ne z)))

lemma j_discr : jAff N * discrAff N = 1728 * pAff N ^ 3 :=
  affine_ext (fun z => by
    rw [← ev_apply, ← ev_apply, map_mul, map_mul, map_pow, map_ofNat, ev_discr, ev_p,
      ev_jAff, j, ← mul_div_assoc, div_mul_cancel₀ _ (discriminant_ne_zero z)]
    ring)

/-! ## Fibers -/

variable {N} {z w : ℍ}

omit [Weighted] in
private lemma ratio {x y : ℂ} {k : ℕ}
    (h : x / frame N z ^ k = y / frame N w ^ k) :
    x = y / (frame N w / frame N z) ^ k := by
  rw [div_pow, div_div_eq_mul_div, ← div_mul_eq_mul_div, ← h,
    div_mul_cancel₀ _ (pow_ne_zero _ (frame_ne z))]

lemma ev_scale (h : ev N z = ev N w) :
    LatticeScale (stdPair w) (stdPair z) (frame N w / frame N z) := by
  apply LatticeScale.of_coeffs (div_ne_zero (frame_ne _) (frame_ne _))
  · apply ratio
    have e := DFunLike.congr_fun h (pAff N)
    rw [ev_p, ev_p] at e
    rw [std_g₂, std_g₂]
    linear_combination tatePeriod ^ 4 * e
  · apply ratio
    have e := DFunLike.congr_fun h (qAff N)
    rw [ev_q, ev_q] at e
    rw [std_g₃, std_g₃]
    linear_combination tatePeriod ^ 6 * e

theorem ev_fiber :
    ev N z = ev N w ↔ ∃ γ : SL(2, ℤ), topRow N γ = mark N ∧ γ • z = w := by
  constructor
  · intro h
    obtain ⟨γ, rfl, hd⟩ := (ev_scale h).modular
    let v := mark N ᵥ* (red N γ).val
    have hv : v = topRow N γ := by
      funext i
      simp [v, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mark, topRow]
    have aux {k : ℕ} (hk : k = 2 ∨ k = 3)
        (e : torsion k (mark N) z / frame N z ^ k =
          torsion k (mark N) (γ • z) / frame N (γ • z) ^ k) :
        torsion k (mark N) z = torsion k v z := by
      dsimp only [v]
      rw [← slash_torsion hk, SL_slash_apply, zpow_neg, zpow_natCast, ← div_eq_mul_inv, hd]
      exact ratio e
    have hx := DFunLike.congr_fun h (xAff N)
    have hy := DFunLike.congr_fun h (yAff N)
    rw [ev_x, ev_x] at hx
    rw [ev_y, ev_y] at hy
    refine ⟨γ, ?_, rfl⟩
    rw [← hv]
    exact (torsion_ext mark_ne (deck_ne mark_ne _)
      (aux (.inl rfl) hx) (aux (.inr rfl) hy)).symm
  · rintro ⟨γ, hγ, rfl⟩
    refine DFunLike.ext _ _ (fun f => ?_)
    rw [ev_apply, ev_apply, ← slash_weight_zero f.val, (rational f).fix γ hγ]

/-! ## Bounds for cuspidal coordinates -/

/-- The twelfth power of a cusp form divided by Δ^k satisfies `Below k`. -/
lemma cusp_below (hf : Rational N k f) (hd : Decays k f) :
    ∃ g : Aff N, g * discrAff N ^ k = normalized k hf ^ 12 ∧ Below k g := by
  obtain ⟨g, hg⟩ : ∃ g : Aff N, g * discrAff N ^ k = normalized k hf ^ 12 := by
    obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp ((unit_discr N).pow k)
    exact ⟨normalized k hf ^ 12 * a, by rw [mul_assoc, mul_comm a, ha, mul_one]⟩
  have ge (z : ℍ) : g.val z = f z ^ 12 / discriminant z ^ k := by
    have h := congrArg (ev N z) hg
    rw [map_mul, map_pow, ev_discr, map_pow, ev_normalized, div_pow, div_pow,
      ← pow_mul, ← pow_mul, Nat.mul_comm k, ← mul_div_assoc] at h
    rw [eq_div_iff (pow_ne_zero _ (discriminant_ne_zero z))]
    exact (div_left_inj' (pow_ne_zero _ (frame_ne z))).mp h
  refine ⟨g, hg, fun γ => ?_⟩
  have ht : Tendsto (fun z => ((f ∣[(k:ℤ)] γ) z)^12 / (E₄ z ^ 3)^k)
      atImInfty (𝓝 0) := by
    have hs : Tendsto (f ∣[(k:ℤ)] γ) atImInfty (𝓝 0) := hd γ
    simpa using! (hs.pow 12).div ((limit_E₄.pow 3).pow k) (by simp)
  refine ht.congr (fun z => ?_)
  have ed : discriminant z = discriminant (γ • z) * (denom γ z ^ 12)⁻¹ := by
    have e := congrFun (weakD.slash_level_one γ) z
    rw [SL_slash_apply, zpow_neg] at e
    exact e.symm
  rw [ge, j, ed, SL_slash_apply, zpow_neg, zpow_natCast, mul_pow, inv_pow,
    div_pow, mul_pow, inv_pow, ← pow_mul, Nat.mul_comm k 12, pow_mul]
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_left_comm _ (discriminant (γ • z) ^ k),
    mul_div_cancel_left₀ _ (pow_ne_zero _ (discriminant_ne_zero _))]

/-- The valuation alternatives for cubic coordinates and a cuspidal form. -/
theorem cusp_alternatives (hf : Rational N k f) (hd : Decays k f)
    {K Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [v.IsTrivialOn ℚ] (χ : Aff N →ₐ[ℚ] K) :
    let p := χ (pAff N)
    let q := χ (qAff N)
    let h := χ (normalized k hf)
    (v p ≤ 1 ∧ v q ≤ 1 ∧ v h ≤ 1 ∧ v (p^3 - 27*q^2) = 1) ∨
      (v p ^ 3 = v q ^ 2 ∧ v (p^3 - 27*q^2) < v p ^ 3 ∧ v h ^ 4 < v p ^ k) := by
  intro p q h
  have ed : χ (discrAff N) = p^3 - 27*q^2 := by
    rw [discrAff, map_sub, map_pow, map_mul, map_ofNat, map_pow]
  rw [← ed]
  rcases le_or_gt (v (χ (jAff N))) 1 with hj | hj
  · exact .inl ⟨val_bounded v χ hj _, val_bounded v χ hj _, val_bounded v χ hj _,
      val_unit v χ hj (unit_discr N)⟩
  have pd : 0 < v (χ (discrAff N)) :=
    pos_iff_ne_zero.mpr ((((unit_discr N).map χ).map v).ne_zero)
  have e₁ : v 1728 = 1 := by
    rw [← map_ofNat (algebraMap ℚ K)]
    exact Valuation.IsTrivialOn.eq_one _ (by norm_num)
  have e₂ : v 27 = 1 := by
    rw [← map_ofNat (algebraMap ℚ K)]
    exact Valuation.IsTrivialOn.eq_one _ (by norm_num)
  have vp : v (χ (jAff N)) * v (χ (discrAff N)) = v p ^ 3 := by
    rw [← map_mul, ← map_mul, j_discr, map_mul, map_ofNat, map_pow,
      map_mul, e₁, one_mul, map_pow]
  have lt : v (χ (discrAff N)) < v p ^ 3 := by
    rw [← vp]
    simpa using mul_lt_mul_of_pos_right hj pd
  refine .inr ⟨?_, lt, ?_⟩
  · rw [← map_pow] at lt
    have hq := v.map_sub_eq_of_lt_left lt
    rw [ed, sub_sub_cancel, map_mul, e₂, one_mul, map_pow, map_pow] at hq
    exact hq.symm
  · obtain ⟨g, hg, hb⟩ := cusp_below hf hd
    have bound := mul_lt_mul_of_pos_right (hb.val_lt v χ hj) (pow_pos pd k)
    rw [← mul_pow, vp, ← map_pow, ← map_pow, ← map_mul, ← map_mul, hg, map_pow,
      map_pow] at bound
    have : (v h ^ 4) ^ 3 < (v p ^ k) ^ 3 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm k, pow_mul (v p)]
      exact bound
    exact lt_of_not_ge (fun ge => this.not_ge (pow_le_pow_left' ge 3))

end

/-! ## Return to the Γ₁ coordinate -/

variable {N : ℕ} {γ δ : SL(2, ℤ)}

lemma rescale_mark (h : Rescale N γ δ) :
    γ ∈ Gamma1 N ↔ topRow N δ = mark N := by
  have hb : topRow N δ 1 = 0 := h.top_right
  have ha : topRow N δ 0 = (γ 0 0 : ZMod N) := congrArg _ h.a
  constructor
  · intro hg
    exact row_ext (ha.trans ((Gamma1_mem ..).mp hg).1) hb
  · intro e
    have a : (γ 0 0 : ZMod N) = 1 := ha.symm.trans (congrFun e 0)
    apply (Gamma1_mem ..).mpr
    exact ⟨a, by simpa [a] using gamma0_ad h.gamma0, Gamma0_mem.mp h.gamma0⟩

lemma rescale_of_gamma1 (h : γ ∈ Gamma1 N) :
    ∃ δ, Rescale N γ δ ∧ topRow N δ = mark N := by
  obtain ⟨δ, e⟩ := Rescale.exists_of_gamma0 (Gamma0_mem.mpr ((Gamma1_mem ..).mp h).2.2)
  exact ⟨δ, e, (rescale_mark e).mp h⟩

lemma rescale_of_mark (h : topRow N δ = mark N) :
    ∃ γ, Rescale N γ δ ∧ γ ∈ Gamma1 N := by
  obtain ⟨γ, e⟩ := Rescale.exists_of_top_right (show (δ 0 1 : ZMod N) = 0 from congrFun h 1)
  exact ⟨γ, e, (rescale_mark e).mpr h⟩

variable [NeZero N]

lemma q_times (z : ℍ) : q N (times N z) = q 1 z := by
  unfold q Function.Periodic.qParam
  rw [coe_times (NeZero.pos N)]
  push_cast
  rw [div_one, mul_left_comm _ (N:ℂ), mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr (NeZero.ne N))]

lemma HasExpansion.times {f : ℍ → ℂ} {s : ℂ⸨X⸩} (hf : HasExpansion N f s) :
    HasExpansion 1 (f ∘ times N) s := by
  filter_upwards [(tendsto_times N).eventually hf] with z hz
  rwa [q_times] at hz

lemma analytic_times_comp {f : ℍ → ℂ} (hf : MDiff f) (z : ℍ) :
    AnalyticAt ℂ ((f ∘ times N) ∘ ofComplex) (z : ℂ) := by
  have h := analytic_times (N := N) z
  have g := holo_at hf (times N (ofComplex z))
  simpa [Function.comp_def] using g.comp
    (f := fun x => (times N (ofComplex x) : ℂ)) h

open scoped ComplexConjugate

omit [NeZero N] in
lemma q_J (z : ℍ) : q N (J • z) = conj (q N z) := by
  simp [q, Function.Periodic.qParam, coe_J_smul, ← Complex.exp_conj, map_ofNat]

lemma Rational.J_apply {f : ℍ → ℂ} {k : ℤ} (hf : Rational N k f) (z : ℍ) :
    f (J • z) = conj (f z) := by
  apply (hf.weak.hasSum (J • z)).unique
  have he (n) : conj ((expansion N f).coeff n) = (expansion N f).coeff n := by
    obtain ⟨r, hr⟩ := mem_rats.mp (hf.rat n)
    rw [← hr, map_ratCast]
  rw [q_J, HasSumAt]
  simpa only [Function.comp_def, map_mul, he, map_zpow₀] using
    HasSum.map (hf.weak.hasSum z) conj (Complex.continuous_conj)

def char (N : ℕ) [NeZero N] (z : ℍ) : Aff N →ₐ[ℚ] ℂ := ev N (times N z)

lemma char_analytic (f : Aff N) (z : ℍ) :
    AnalyticAt ℂ (fun x => char N (ofComplex x) f) (z : ℂ) :=
  analytic_times_comp (rational f).weak.holo z

lemma char_expansion (f : Aff N) :
    HasExpansion 1 (fun z => char N z f) (expansion N f.val) :=
  (rational f).weak.has.times

lemma char_conj (f : Aff N) (z : ℍ) : char N (J • z) f = conj (char N z f) := by
  rw [char, times_J]
  exact (rational f).J_apply _

/-! ## Pullback of cusp forms -/

lemma pulled_cusp {k : ℤ} (f : CuspForm (Gamma1 N) k)
    (hr : ∀ n, ∃ r : ℚ, (r : ℂ) = (qExpansion 1 f).coeff n) :
    Rational N k (f ∘ divideBy N) ∧ Decays k (f ∘ divideBy N) := by
  have inv (δ : SL(2, ℤ)) (hδ : topRow N δ = mark N) :
      (f ∘ divideBy N) ∣[k] δ = (f ∘ divideBy N) := by
    obtain ⟨γ, e, hγ⟩ := rescale_of_mark hδ
    funext z
    obtain ⟨z, rfl⟩ := (times_bijective N).2 z
    rw [SL_slash_apply, Function.comp_apply, Function.comp_apply, ← e.smul,
      divideBy_times, divideBy_times, e.denom_eq, ← SL_slash_apply, fixed f γ hγ]
  have inv' : InvAt k Γ(N) (f ∘ divideBy N) := by
    intro δ hδ
    apply inv
    rw [topRow, show red N δ = 1 from hδ]
    exact row_ext rfl rfl
  have g : Global k (f ∘ divideBy N) := by
    convert! ((of_gamma1 f).slash (Bmat 1 0 N)).smul (N:ℂ)
    have hp : 0 < (1:ℚ) * N := by simp [NeZero.pos]
    funext z
    have e : toReal (Bmat 1 0 N) • z = divideBy N z := by
      apply UpperHalfPlane.ext
      rw [smul_B hp, coe_divideBy]
      simp
    rw [Pi.smul_apply, slash_B hp, e, smul_eq_mul, Rat.cast_one, Rat.cast_natCast,
      one_zpow, mul_one, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
    rfl
  have hw : Weak N k (f ∘ divideBy N) := weak_gamma (g.bundle inv')
  refine ⟨⟨hw, inv, ?_⟩, decays (g.bundle inv')⟩
  have s := hw.has.times
  rw [show (f ∘ divideBy N) ∘ times N = ⇑f from funext fun z => congrArg f (divideBy_times z)] at s
  rw [s.unique (has_gamma1 f), over_coe]
  exact fun n => mem_rats.mpr (hr n)

variable [Weighted]

lemma char_surjective (N : ℕ) [NeZero N] : Function.Surjective (char N) :=
  (ev_surjective N).comp (times_bijective N).2

private def diamondLower (h : Lower N δ) : Aff N →ₐ[ℚ] Aff N :=
  RingHom.toRatAlgHom {
    toFun f := ⟨_, (rational f).lower h⟩
    map_one' := Subtype.ext (one_slash δ)
    map_mul' _ _ := Subtype.ext (mul_slash_SL2 0 0 δ _ _)
    map_zero' := Subtype.ext (SlashAction.zero_slash ..)
    map_add' _ _ := Subtype.ext (SlashAction.add_slash ..) }

lemma diamond (h : γ ∈ Gamma0 N) :
    ∃ F : Aff N →ₐ[ℚ] Aff N, ∀ z f, char N z (F f) = char N (γ • z) f := by
  obtain ⟨δ, e⟩ := Rescale.exists_of_gamma0 h
  refine ⟨diamondLower (δ := δ) e.top_right, fun z f => ?_⟩
  rw [char, char, e.smul]
  exact slash_weight_zero f.val δ _

variable [Fact (5 ≤ N)]

theorem char_fiber {z w : ℍ} :
    char N z = char N w ↔ ∃ γ ∈ Gamma1 N, γ • z = w := by
  rw [char, char, ev_fiber]
  constructor
  · rintro ⟨δ, hδ, he⟩
    obtain ⟨γ, e, hγ⟩ := rescale_of_mark hδ
    exact ⟨γ, hγ, (times_bijective N).1 ((e.smul z).trans he)⟩
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨δ, e, hδ⟩ := rescale_of_gamma1 hγ
    exact ⟨δ, hδ, (e.smul z).symm⟩

lemma frame_smul (h : γ ∈ Gamma1 N) (z : ℍ) :
    frame N (times N (γ • z)) = denom γ z * frame N (times N z) := by
  obtain ⟨δ, e, hδ⟩ := rescale_of_gamma1 h
  have he := congrFun (rational_frame.fix δ hδ) (times N z)
  rw [SL_slash_apply, e.denom_eq, zpow_neg, zpow_one, ← div_eq_mul_inv,
    div_eq_iff (denom_ne_zero _ _)] at he
  rw [e.smul, he, mul_comm]

lemma diamond_frame (h : γ ∈ Gamma0 N) :
    ∃ r : Aff N, ∀ z, char N z r =
      frame N (times N (γ • z)) / denom γ z / frame N (times N z) := by
  obtain ⟨δ, e⟩ := Rescale.exists_of_gamma0 h
  refine ⟨normalized 1 (rational_frame.lower (γ := δ) e.top_right), fun z => ?_⟩
  rw [char, ev_normalized, SL_slash_apply, e.denom_eq, e.smul,
    zpow_neg, zpow_one, pow_one, ← div_eq_mul_inv]

omit [Weighted] in
lemma arg_mark (z : ℍ) : arg (mark N) (times N z) = z := by
  rw [arg, mark_one, show mark N 1 = 0 from rfl, ZMod.val_zero,
    coe_times (NeZero.pos N), Nat.cast_one, Nat.cast_zero, add_zero, one_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

lemma char_x (z : ℍ) :
    char N z (xAff N) = weierX (times N z) z / frame N (times N z)^2 := by
  rw [char, ev_x, torsion, arg_mark]
  rfl

lemma char_y (z : ℍ) :
    char N z (yAff N) = weierY (times N z) z / frame N (times N z)^3 := by
  rw [char, ev_y, torsion, arg_mark]
  rfl

/-! ## Arithmetic Taylor expansions -/

def Tame (p : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ p 0 ∧ ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, iteratedDeriv n p 0 / n.factorial ∈
    Algebra.adjoin ℤ {(D : ℂ)⁻¹}

omit [Fact (5 ≤ N)] [Weighted] in
lemma HasExpansion.tame {s : ℂ⸨X⸩} {f : ℍ → ℂ} (hs : HasExpansion N f s)
    (hb : IsBoundedAtImInfty f)
    (h : ∃ D : ℕ, 0 < D ∧ Over (Algebra.adjoin ℤ {(D : ℂ)⁻¹}).toSubring s) :
    ∃ p, Tame p ∧ f =ᶠ[atImInfty] p ∘ q N := by
  have ha := hs.atZero
  obtain ⟨p, hp, he⟩ := ha.meromorphicAt.meromorphicOrderAt_nonneg_iff.mp
    (by rw [← ha.orderTop]; exact hs.bounded_iff.mp hb)
  obtain ⟨D, hD, hs'⟩ := h
  rw [(ha.congr he).unique (.taylor hp), over_coe] at hs'
  refine ⟨p, ⟨hp, D, hD, fun n => ?_⟩, hs.comp_q.symm.trans (he.comp_tendsto (tendsto_q N))⟩
  rw [← coeff_taylorSeries]
  exact hs' n

lemma frame_tame :
    ∃ p, Tame p ∧ p 0 = 1 ∧ ∀ᶠ z in atImInfty, frame N (times N z) = p (q 1 z) := by
  have ht := (limit_frame (N := N)).comp (tendsto_times N)
  obtain ⟨p, hp, e⟩ := (rational_frame (N := N)).weak.has.times.tame (ht.isBigO_one ℝ)
    (rational_frame.weak.small.good rational_frame.rat)
  exact ⟨p, hp, tendsto_nhds_unique (hp.1.continuousAt.tendsto.comp (tendsto_q_zero 1))
    (ht.congr' e), e⟩

omit [Fact (5 ≤ N)] in
lemma char_tame (f : Aff N) :
    ∃ (d : ℕ) (p : ℂ → ℂ), Tame p ∧ ∀ᶠ z in atImInfty, char N z f * q 1 z ^ d = p (q 1 z) := by
  obtain ⟨d, hd⟩ := (char_expansion f).expands.slow
  obtain ⟨D, hD, h⟩ := (rational f).weak.small.good (rational f).rat
  exact ⟨d, ((char_expansion f).mul (HasExpansion.q_one.pow d)).tame hd
    ⟨D, hD, h.mul ((show Over _ (HahnSeries.single (↑(1:ℕ) : ℤ) 1) from by
      intro i
      rw [HahnSeries.coeff_single]
      split
      · exact one_mem _
      · exact zero_mem _).pow d)⟩⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
