module

public import OAI.NumberTheory.ShaAV.Seed.Inner.Contraction
public import OAI.NumberTheory.ShaAV.Analytic.Defs
import OAI.NumberTheory.ShaAV.Analytic.UltraLip
import OAI.NumberTheory.ShaAV.Analytic.Cauchy

/-!
# Weighted jet criterion for a stable inner patch

In the open unit polydisc at a finite world, we prescribe a target
system with weighted jets `X_i^(n i) - c`, for unit exponents and
small nonzero `c`.

The intended zeros have coordinate absolute values `ρ i = |c|^(1/(n i))`.
We use two estimates on the error (deviation from the exact diagonal
system): integrality at radius 1, and smallness compared to `|c|` at
radius `ρ`. For the second, high-weight terms are cheap because of the
scaling; the low-weight terms are controlled using the jet prescription
and the precision to which the target is achieved.

Then:
* On the closed inner polydisc, the contraction result applies.
* There are no zeros in the rest of the open unit polydisc, by
  interpolation of coefficient bounds.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.RankCircuits.EC.World
open MvPowerSeries
namespace SAV.Inner

variable {ι : Type*} {w : World} {n : ι → ℕ} {c : ℂ}
    {ρ : ι → ℝ} {f : ι → (ι → ℂ) → ℂ} {B : ℝ}

private theorem swap_pow {x : ℝ} (hx : 0 ≤ x) (t : ℝ) (k : ℕ) :
    (x ^ t) ^ k = (x ^ k) ^ t := by
  rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]

private theorem coeff_unit {F : MvPowerSeries ι ℂ} (h : w.CoeffBound (fun _ => 1) F 1)
    (α : ι →₀ ℕ) : w.v (coeff α F) ≤ 1 := by
  simpa only [monomialValue_const, one_pow, mul_one] using h α

/-- Interpolate coefficient bounds between the unit and inner radii. -/
private theorem interpolate (hρ : ∀ i, 0 ≤ ρ i) {F : MvPowerSeries ι ℂ}
    (h₁ : w.CoeffBound (fun _ => 1) F 1) (h₂ : w.CoeffBound ρ F B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    w.CoeffBound (fun i => ρ i ^ t) F (B ^ t) := by
  intro α
  have hmono : monomialValue α (fun i => ρ i ^ t) = monomialValue α ρ ^ t := by
    unfold monomialValue Finsupp.prod
    rw [← Real.finsetProd_rpow _ _ (fun i _ => pow_nonneg (hρ i) _)]
    exact Finset.prod_congr rfl fun i _ => swap_pow (hρ i) _ _
  have hm := monomialValue_nonneg α hρ
  have ha := w.v.nonneg (coeff α F)
  rw [hmono]
  apply le_trans _ (Real.rpow_le_rpow (mul_nonneg ha hm) (h₂ α) ht)
  rw [Real.mul_rpow ha hm]
  gcongr
  exact (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge_of_imp ha (coeff_unit h₁ α) ht' (by simp))

/-- Conclusions of the analytic patch argument. -/
structure Patch (w : World) (n : ι → ℕ) (c : ℂ)
    (ρ : ι → ℝ) (f : ι → (ι → ℂ) → ℂ) : Prop where
  near : ∃ B, NearDiagonal w n c ρ f B
  inside (i) : ρ i < 1
  all_in {x} : x ∈ w.disc (fun _ => 1) → (∀ i, f i x = 0) → x ∈ w.cdisc ρ

private theorem patch_of_coeff [Fintype ι] [Mist.Ultra w.v]
    (hn : ∀ i, 0 < n i) (hu : ∀ i, w.v (n i : ℂ) = 1)
    (hp : ∀ i, 0 < ρ i) (hs : ∀ i, ρ i ^ n i = w.v c)
    (hr : ∀ i, ρ i < 1) (hB : 0 ≤ B) (hB' : B < w.v c)
    (h : ∀ i, ∃ E, w.HasSeries (fun _ => 1) (error n c f i) E ∧
      w.CoeffBound (fun _ => 1) E 1 ∧ w.CoeffBound ρ E B) :
    Patch w n c ρ f := by
  choose E serr e₁ e₂ using h
  have summ {x} (hx : x ∈ w.cdisc ρ) (i) := serr i x (cdisc_subset_disc _ hr hx)
  refine ⟨⟨B, hn, hu, hB', hB, hp, hs,
    fun hx i => (e₂ i).ultra_value hx (summ hx i),
    fun hx hy _ hd hxy i => (e₂ i).ultra_lip hx hy (summ hx i) (summ hy i) hd hxy⟩,
    hr, ?_⟩
  intro x hx hz j
  apply le_of_pow_le_pow_left₀ (hn j).ne' (hp j).le
  rw [hs]
  obtain ⟨i, -, hmax⟩ := Finset.univ.exists_max_image
    (fun i => w.v (x i) ^ n i) ⟨j, Finset.mem_univ _⟩
  apply (hmax j (Finset.mem_univ _)).trans
  by_contra! hc
  -- Interpolate precisely to a polydisc just containing this putative outer zero.
  obtain ⟨t, ⟨ht, ht'⟩, htval⟩ : w.v (x i) ^ n i ∈
      (fun t : ℝ => w.v c ^ t) '' Set.Ioo 0 1 := by
    have := (hB.trans_lt hB').ne'
    exact intermediate_value_Ioo' zero_le_one (by fun_prop (disch := exact Or.inl this))
      ⟨(Real.rpow_one _).trans_lt hc, (pow_lt_one₀ (w.v.nonneg _) (hx i)
        (hn i).ne').trans_eq (Real.rpow_zero _).symm⟩
  change w.v c ^ t = _ at htval
  have hd : x ∈ w.cdisc (fun i => ρ i ^ t) := by
    intro k
    refine le_of_pow_le_pow_left₀ (hn k).ne' (Real.rpow_nonneg (hp k).le _) ?_
    rw [swap_pow (hp k).le, hs, htval]
    exact hmax k (Finset.mem_univ _)
  have hint := interpolate (fun i => (hp i).le) (e₁ i) (e₂ i) ht.le ht'.le
  have he := (hint.ultra_value hd (serr i x hx)).trans_lt
    ((Real.rpow_lt_rpow hB hB' ht).trans_eq htval)
  rw [error, hz, zero_sub, w.v.map_neg] at he
  mist only [he, hc]

/-- At the inner radii, monomials of weight above the cutoff are uniformly small. -/
private theorem high_decay (hn : ∀ i, 0 < n i)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hp : ∀ i, 0 < ρ i) (hs : ∀ i, ρ i ^ n i = r)
    {wt : ι → ℕ} {N : ℕ} (hN : 0 < N) (hw : ∀ i, n i * wt i ≤ N) :
    ∃ D, 0 ≤ D ∧ D < r ∧ ∀ α : ι →₀ ℕ, N < α.weight wt → monomialValue α ρ ≤ D := by
  let s := r ^ (N : ℝ)⁻¹
  have hpos : 0 < s := Real.rpow_pos_of_pos hr _
  have hlt : s < 1 := Real.rpow_lt_one hr.le hr' (by positivity)
  have he : s ^ N = r := Real.rpow_inv_natCast_pow hr.le hN.ne'
  have hm : ρ ≤ fun i => s ^ wt i := by
    intro i
    apply le_of_pow_le_pow_left₀ (hn i).ne' (pow_nonneg hpos.le _)
    rw [hs, ← he, ← pow_mul, mul_comm]
    exact pow_le_pow_of_le_one hpos.le hlt.le (hw i)
  refine ⟨s ^ (N + 1), pow_nonneg hpos.le _,
    (pow_lt_pow_right_of_lt_one₀ hpos hlt N.lt_succ_self).trans_eq he, fun α hα => ?_⟩
  apply (monomialValue_mono α (fun i => (hp i).le) hm).trans
  apply le_trans _ (pow_le_pow_of_le_one hpos.le hlt.le (show N + 1 ≤ α.weight wt from hα))
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact le_of_eq (Finset.prod_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm, pow_mul])

/-- Weighted jet criterion. The actual system `f` is bounded by one;
on the inner polydisc it closely approximates a target `t` having the
specified jets. -/
theorem patch_of_jets [Fintype ι] [Mist.Ultra w.v]
    (hn : ∀ i, 0 < n i) (hu : ∀ i, w.v (n i : ℂ) = 1)
    (hc : 0 < w.v c) (hc' : w.v c < 1)
    (hp : ∀ i, 0 < ρ i) (hs : ∀ i, ρ i ^ n i = w.v c)
    {wt : ι → ℕ} {N : ℕ} (hN : 0 < N) (hw : ∀ i, n i * wt i ≤ N)
    {t : ι → (ι → ℂ) → ℂ} {F T : ι → MvPowerSeries ι ℂ}
    (hf : ∀ i, w.HasSeries (fun _ => 1) (f i) (F i))
    (ht : ∀ i, w.HasSeries (fun _ => 1) (t i) (T i))
    (jets : ∀ i (α : ι →₀ ℕ), α.weight wt ≤ N →
      coeff α (T i) = coeff α (X i ^ n i - C c))
    (bound : ∀ i, ∀ x ∈ w.disc (fun _ => 1), w.v (f i x) ≤ 1)
    (hB : B < w.v c)
    (approx : ∀ i, ∀ x ∈ w.disc ρ, w.v (f i x - t i x) ≤ B) :
    Patch w n c ρ f := by
  obtain ⟨D, hD, hD', decay⟩ := high_decay hn hc hc' hp hs hN hw
  have hr i : ρ i < 1 := lt_of_not_ge fun h => hc'.not_ge ((one_le_pow₀ h).trans_eq (hs i))
  refine patch_of_coeff hn hu hp hs hr (hD.trans (le_max_left D B)) (max_lt hD' hB)
    (fun i => ?_)
  let M : MvPowerSeries ι ℂ := X i ^ n i - C c
  have m : w.HasSeries (fun _ => 1) (fun x => x i ^ n i - c) M := by
    have mx := w.hasSeries_poly (fun _ => 1) (MvPolynomial.X i ^ n i)
    simp only [map_pow, MvPolynomial.eval_X, MvPolynomial.coe_pow, MvPolynomial.coe_X] at mx
    exact mx.sub (w.hasSeries_C _ c)
  have hunit := (((hf i).sub m).gauss (B := 1) (fun x hx => by
    have := pow_le_one₀ (w.v.nonneg _) (hx i).le (n := n i)
    mist only [bound i x hx, this, hc'])).coeffBound (fun _ => zero_lt_one)
  refine ⟨_, (hf i).sub m, hunit, fun α => ?_⟩
  rcases le_or_gt (α.weight wt) N with hlo | hhi
  · have hle : ρ ≤ fun _ => 1 := fun i => (hr i).le
    have hsmall := ((((hf i).sub (ht i)).restrict hle).gauss
      (approx i)).coeffBound hp α
    rw [map_sub, jets i α hlo] at hsmall
    rw [map_sub]
    exact hsmall.trans (le_max_right ..)
  · have := monomialValue_nonneg α (fun i => (hp i).le)
    exact ((mul_le_of_le_one_left this (coeff_unit hunit α)).trans
      (decay α hhi)).trans (le_max_left ..)

end SAV.Inner
