module
public import OAI.NumberTheory.ShaAV.MX.Loc.Peaks
import OAI.NumberTheory.ShaAV.Inf.Fraction
import OAI.NumberTheory.ShaAV.Analytic.Gauss

/-!
## Peak cutoff bounds

We check that the rational cutoff associated to a sum over a subset
of peaks behaves approximately like the subset indicator. We work
directly in power series with Gauss bounds.

Though normalized coordinates (leading coefficient 1) need not themselves
have reasonable bounds, at each site some other affine chart does.
In the key calculation, scale all linear forms by the same series, and
look in this chart on a sufficiently tiny polydisc. The separation
of distinct sites ensures the Hermitian gap survives there.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC MvPowerSeries Real Finset

namespace SAV.MX.Loc.ArrayData

variable {X : PV} {S : Type} [Fintype S] {n : ℕ} (G : ArrayData X S n)
  {σ : Type}

@[money_unfold] private def r : ℝ := exp (-G.L^4)
@[money_unfold] private def ρ : ℝ := G.r * G.r

variable (t : X.Arc σ) (x : S)

private def ℓ (y : S) := t.form 1 (peak X G.e (G.pt y))

private def ratio (y : S) := G.ℓ t y * (G.ℓ t x)⁻¹

private def centerRatio (y : S) :=
  peak X G.e (G.pt y) (G.pt x) / peak X G.e (G.pt x) (G.pt x)

private lemma center_bound (y : S) :
    G.w.v (G.centerRatio x y) ≤ 1 - 4 * dist (G.pos x) (G.pos y) ^ 2 / G.L := by
  rw [centerRatio, map_div₀, dist_comm]
  exact (peak_decay ..).trans (sub_le_sub_left (G.metric y x) _)

private lemma ℓ_aff (y : S) (i : X.ι) :
    G.ℓ t y * Ring.inverse (t.coord i) =
      ∑ j, C (peakCoeff X G.e (G.pt y) j) * t.aff i j := by
  rw [ℓ, peak, PV.Inf.form_sum _ _
    (fun j _ => (X.forms 1).smul_mem _ (X.var_mem j)), sum_mul]
  refine sum_congr rfl (fun j _ => ?_)
  rw [PV.Inf.form_smul _ _ (X.var_mem j), PV.Inf.form_var, Algebra.smul_def,
    MvPowerSeries.algebraMap_apply, mul_assoc]
  rfl

private lemma cancel {f : MvPowerSeries σ ℂ} (hf : IsUnit f) : f * f⁻¹ = 1 :=
  MvPowerSeries.mul_inv_cancel f ((hf.map constantCoeff).ne_zero)

variable {G t x} (ht : G.Fits x t)
include ht

private lemma self_unit : IsUnit (G.ℓ t x) :=
  t.unit_form.mpr (by rw [ht.base]; exact peak_ne _ _ _)

private lemma ratio_self : G.ratio t x x = 1 :=
  cancel (self_unit ht)

private lemma self_mul_ratio (y : S) : G.ℓ t x * G.ratio t x y = G.ℓ t y := by
  rw [ratio, mul_left_comm, cancel (self_unit ht), mul_one]

variable [Finite σ]

/-- Read in the bounded affine chart, additionally scaling by a constant. -/
private lemma normalized :
    ∃ u : MvPowerSeries σ ℂ, ∀ y : S,
      constantCoeff (G.ℓ t y * u) = G.centerRatio x y ∧
      G.w.Gauss (fun _ => G.r) (G.ℓ t y * u) (2 * G.L) := by
  obtain ⟨i,hi⟩ := X.exists_peak G.w (G.pt x)
  let c := X.coord (G.pt x) i / peak X G.e (G.pt x) (G.pt x)
  have hc : G.w.v c ≤ 1 := by
    unfold c
    rw [map_div₀, hi.eq,
      div_le_one (G.w.v.pos_iff.mpr (peak_ne _ _ _))]
    exact peak_self_ge ..
  refine ⟨Ring.inverse (t.coord i) * C c, fun y => ⟨?_,?_⟩⟩
  · rw [← mul_assoc, map_mul, constantCoeff_C, ← Aug.res_series, ℓ, map_mul, t.res_form,
      Aug.map_inverse, t.reduce, ht.base, Ring.inverse_eq_inv, centerRatio]
    dsimp [c]
    field_simp [hi.ne]
  · rw [← mul_assoc, G.ℓ_aff]
    have h := G.w.gauss_sum univ (show 0 ≤ (2:ℝ) by norm_num) (fun j _ =>
      ((G.w.gauss_C _ (peakCoeff X G.e (G.pt y) j)).mul (ht.bound i hi j)).mono
        (by linarith [show G.w.v _ ≤ 1 from peakCoeff_le X G.e (G.pt y) j]))
    apply (h.mul ((G.w.gauss_C _ c).mono hc)).mono
    rw [w, World.loss_inf, card_univ]
    linarith [G.ambient]

private lemma ratio_bound (y : S) (hne : x ≠ y) :
    G.w.Gauss (fun _ => G.ρ) (G.ratio t x y)
      (exp (-(dist (G.pos x) (G.pos y) ^ 2 / G.L))) := by
  obtain ⟨u,hu⟩ := normalized ht
  let d z := dist (G.pos x) (G.pos z) ^ 2 / G.L
  have hc z : G.w.v (G.centerRatio x z) ≤ 1 - 4 * d z := by
    simpa [d, mul_div_assoc] using G.center_bound x z
  have hd z : 0 ≤ d z := by money
  have hdy : d y < 1 := by linarith [hc y, G.w.v.nonneg (G.centerRatio x y)]
  have he z : G.w.Gauss (fun _ => G.ρ)
      (G.ℓ t z * u - C (G.centerRatio x z)) (d y) := by
    have hbase := (hu z).2.sub' (G.w.gauss_C _ (G.centerRatio x z))
    apply (hbase.shrink (by rw [map_sub, (hu z).1, constantCoeff_C, sub_self])
      (show 0 < G.r by money) (by money)).mono
    have hcz : G.w.v (G.centerRatio x z) ≤ 1 := by linarith [hc z, hd z]
    money only [G.sep x y hne, hcz]
  have hx := he x
  rw [centerRatio, div_self (peak_ne _ _ _), map_one] at hx
  have hy := (he y).add' (G.w.gauss_C _ (G.centerRatio x y))
  rw [sub_add_cancel] at hy
  have heq : G.ℓ t y * u * (G.ℓ t x * u)⁻¹ = G.ratio t x y := by
    have hi := cancel (hx.isUnit_one hdy (fun _ => by money))
    calc
      _ = G.ratio t x y * ((G.ℓ t x * u) * (G.ℓ t x * u)⁻¹) := by
        rw [← self_mul_ratio ht y]; ring
      _ = _ := by rw [hi, mul_one]
  rw [← heq]
  apply (hy.mul (hx.inv_one hdy)).mono
  apply le_trans _ (add_one_le_exp (-(d y)))
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < 1 - d y)]
  linarith [hc y, hd y, sq_nonneg (d y)]

private def rel (G : ArrayData X S n) (t : X.Arc σ) (x : S) (N : ℕ) (s : Finset S) :=
  ∑ y ∈ s, G.ratio t x y ^ N

omit [Finite σ] in
private lemma form_burst (N : ℕ) (s : Finset S) :
    t.form N (G.burst N s) = G.ℓ t x ^ N * G.rel t x N s := by
  have h (y : S) : peak X G.e (G.pt y) ^ N ∈ X.forms N := by
    simpa using X.pow_mem (peak_mem X G.e (G.pt y)) N
  rw [burst, rel, PV.Inf.form_sum _ _ (fun y _ => h y), mul_sum]
  refine sum_congr rfl (fun y _ => ?_)
  rw [← mul_pow, self_mul_ratio ht]
  simpa [ℓ] using t.form_pow (peak_mem X G.e (G.pt y)) N

private lemma gauss_rel (N : ℕ) (s : Finset S)
    (b : ℝ) (hb : 0 ≤ b) (hx : x ∉ s) (hs : ∀ y ∈ s, b ≤ dist (G.pos x) (G.pos y)) :
    G.w.Gauss (fun _ => G.ρ) (G.rel t x N s) (exp (G.L^3) * exp (-(N * b^2 / G.L))) := by
  have h (y) (hy : y ∈ s) : G.w.Gauss (fun _ => G.ρ)
      (G.ratio t x y ^ N) (exp (-(N * b^2 / G.L))) := by
    apply ((ratio_bound ht y (by rintro rfl; exact hx hy)).pow N).mono
    rw [← exp_nat_mul, mul_neg, ← mul_div_assoc]
    have := hs y hy
    have hL : 0 < G.L := by money
    gcongr
  apply (G.w.gauss_sum s (exp_pos _).le h).mono
  rw [w, World.loss_inf]
  gcongr
  exact (Nat.cast_le.mpr (card_le_univ s)).trans G.many

private lemma near_one (N : ℕ) (hN : exp (G.L^4) ≤ N) :
    G.w.Gauss (fun _ => G.ρ) (G.rel t x N univ - 1) (1/2) := by
  classical
  have heq : G.rel t x N univ - 1 = G.rel t x N (univ.erase x) := by
    rw [rel, rel, ← sum_erase_add _ _ (mem_univ x), ratio_self ht, one_pow, add_sub_cancel_right]
  rw [heq]
  apply (gauss_rel ht N (univ.erase x) (exp (-G.L^2)) (exp_pos _).le (notMem_erase _ _)
    (fun y hy => G.sep _ _ (mem_erase.mp hy).1.symm)).mono
  money only [hN]

private lemma unit_rel (N : ℕ) (hN : exp (G.L^4) ≤ N) : IsUnit (G.rel t x N univ) :=
  (near_one ht N hN).isUnit_one (by norm_num) (fun _ => by money)

private lemma unit_burst (N : ℕ) (hN : exp (G.L^4) ≤ N) :
    IsUnit (t.form N (G.burst N univ)) := by
  rw [form_burst ht]
  exact ((self_unit ht).pow _).mul (unit_rel ht N hN)

private lemma quotient (N : ℕ) (hN : exp (G.L^4) ≤ N) (s : Finset S) :
    t.form N (G.burst N s) * (t.form N (G.burst N univ))⁻¹ =
      G.rel t x N s * (G.rel t x N univ)⁻¹ := by
  apply (unit_burst ht N hN).mul_left_cancel
  rw [mul_left_comm, cancel (unit_burst ht N hN), mul_one, form_burst ht, form_burst ht,
    mul_assoc, mul_left_comm (G.rel t x N univ), cancel (unit_rel ht N hN), mul_one]

private lemma cutoff_error (N : ℕ) (hN : exp (G.L^4) ≤ N)
    (b : ℝ) (hb : 0 ≤ b)
    (s : Finset S) (hs : ∀ y, dist (G.pos x) (G.pos y) ≤ b → (x ∈ s ↔ y ∈ s))
    [DecidableEq S] :
    G.w.Gauss (fun _ => G.ρ)
      ((if x ∈ s then 1 else 0) - t.form N (G.burst N s) * (t.form N (G.burst N univ))⁻¹)
      (exp (G.L^3) * exp (-(N * b^2 / G.L)) * 2) := by
  have hd : G.w.Gauss (fun _ => G.ρ) (G.rel t x N univ)⁻¹ 2 := by
    convert (near_one ht N hN).inv_one (by norm_num) using 1
    norm_num
  rw [quotient ht N hN]
  split
  · rename_i hx
    rw [← cancel (unit_rel ht N hN), ← sub_mul,
      show G.rel t x N univ - G.rel t x N s = G.rel t x N sᶜ from
        sub_eq_iff_eq_add.mpr (sum_compl_add_sum _ _).symm]
    exact (gauss_rel ht N sᶜ b hb (by simpa) (fun y hy => le_of_not_gt fun h =>
      mem_compl.mp hy ((hs y h.le).mp hx))).mul hd
  · rename_i hx
    rw [zero_sub]
    exact ((gauss_rel ht N s b hb hx (fun y hy => le_of_not_gt fun h =>
      hx ((hs y h.le).mpr hy))).mul hd).neg

omit ht

lemma cutoff (G : ArrayData X S n) : G.Cutoff where
  unit ht N hN := unit_burst ht N hN
  approx := by
    intro σ _ x t ht N hN τ b hτ hb hmesh s hs a ha _
    have hp : 0 < G.ρ := by money
    apply le_of_mul_le_mul_right _ (pow_pos hp a.degree)
    apply ((cutoff_error ht N hN b hb s hs).coeff_uniform hp a).trans
    rw [ρ, r, ← exp_add (-G.L^4), ← exp_nat_mul]
    money only [ha,hτ,hmesh]

end SAV.MX.Loc.ArrayData
