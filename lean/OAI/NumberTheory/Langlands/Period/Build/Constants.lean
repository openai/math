module

public import OAI.NumberTheory.Langlands.Period.Build.Kummer
public import OAI.ArithmeticGeometry.Langlands.PeriodInertia
public import OAI.ArithmeticGeometry.Langlands.FF.Estimates
import OAI.NumberTheory.Langlands.SenDensity
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Analysis.Real.Cardinality

/-!
# Algebraic constants in the meromorphic ring

An algebraic x in the fraction field of the larger plus ring has
integral valuation.

* Taking the product over its conjugates, we see that every Gauss norm
  extends the absolute value on x.
* Gauss norms in radius s are values of the form `p^i * r^s`, with
  r in the countable value group of Cp. As s varies, a constant value
  must therefore be of the form `p^i`.

Thus the field of algebraic constants is unramified.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Build

open ArithmeticGeometry.Langlands

open FF FF.B

variable [Theory] [Theta] [TLaws] [PeriodRings] [PeriodRingModel] [PeriodRealization]
    {p : ℕ} [Fact p.Prime]

local notation "k" => ℚ_[p]
local notation "L" => QpBar p
local notation "j" => algebraMap L (BdR p)

omit [Theory] [Theta] [TLaws] [PeriodRings] [PeriodRingModel] [PeriodRealization] in
open IntermediateField in
private theorem norm_data (x : L) :
    ∃ (I : Type) (_ : Fintype I), Nonempty I ∧
      ∃ (g : I → Gp p) (c : k), algebraMap _ _ c = ∏ i, g i • x := by
  have := adjoin.finiteDimensional (K := k) (Algebra.IsIntegral.isIntegral x)
  let I := k⟮x⟯ →ₐ[k] L
  let g (σ : I) : Gp p :=
    (Algebra.IsAlgebraic.algEquivEquivAlgHom k L).symm (σ.liftNormal L)
  refine ⟨I, inferInstance, ⟨k⟮x⟯.val⟩, g, Algebra.norm k (AdjoinSimple.gen k x), ?_⟩
  rw [Algebra.norm_eq_prod_embeddings]
  exact Finset.prod_congr rfl fun σ _ =>
    (σ.liftNormal_commutes L (AdjoinSimple.gen k x)).symm

section

variable {I : Region}

local notation "A" => Bt p (Cp p) I

public theorem gauss_ratio (x : L) (a b : A) (hI : (1 : ℝ) ∈ I)
    (h : j x * germ p hI b = germ p hI a)
    {s : ℝ} (hs : s ∈ I) :
    ‖x‖ * gauss s b = gauss s a := by
  obtain ⟨I, _, _, g, c, hc⟩ := norm_data x
  have hn (i) : ‖g i • x‖ = ‖x‖ :=
    norm_apply_of_isAlgebraic (g i).toAlgHom x (Algebra.IsAlgebraic.isAlgebraic _)
  have hc' : ‖c‖ = ‖x‖ ^ Fintype.card I := by
    simpa only [norm_algebraMap'', norm_prod, hn, Finset.prod_const, Finset.card_univ]
      using congrArg norm hc
  have he : c • ∏ i, (g i • b) = ∏ i, (g i • a) := by
    apply germ_injective hI
    rw [map_smul, map_prod, map_prod, Algebra.smul_def, IsScalarTower.algebraMap_apply _ L,
      hc, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← BdR.smul_bar, ← smul_germ, ← smul_germ, ← smul_mul', h]
  let G : A →* ℝ := ⟨⟨gauss s, gauss_one _⟩, fun x y => gauss_mul s x y⟩
  have hp (y : A) : gauss s (∏ i, (g i • y)) = gauss s y ^ Fintype.card I := by
    calc
      _ = ∏ i, gauss s (g i • y) := map_prod G _ _
      _ = _ := by simp only [gauss_smul_galois _ _ hs,
        Finset.prod_const, Finset.card_univ]
  apply (pow_left_inj₀ (mul_nonneg (norm_nonneg _) (gauss_nonneg ..))
    (gauss_nonneg ..) (Fintype.card_pos (α := I)).ne').mp
  rw [mul_pow, ← hc', ← hp, ← hp, ← gauss_smul, he]

end

open TopologicalSpace

variable [Estimates]

local notation "A" => Bt p (Cp p) tailOne
local notation "f" => germ p tail_one

private theorem integral_norm (x : L) (hx : x ≠ 0) (a b : A) (hb : b ≠ 0)
    (h : j x * f b = f a) : ∃ i : ℤ, ‖x‖ = (p : ℝ) ^ i := by
  let u := denseSeq (Cp p)
  have hp : (0 : ℝ) < p := (one_lt_p p).trans' zero_lt_one
  have step (r : ℝ) : ∃ k' : ℤ × ℕ,
      0 < ‖u k'.2‖ ∧ ‖x‖ = (p : ℝ) ^ k'.1 * ‖u k'.2‖ ^ (1 + Real.exp r) := by
    have h1 : 1 ≤ 1 + Real.exp r := le_add_of_nonneg_right (Real.exp_pos r).le
    have hs : 1 + Real.exp r ∈ tailOne := Region.mem_plusTail.mpr h1
    obtain ⟨i, y, hi⟩ := gauss_eq_weight hs a
    obtain ⟨l, z, hl⟩ := gauss_eq_weight hs b
    let w := y.sharp / z.sharp
    have e : ‖x‖ = (p : ℝ) ^ (i-l) * ‖w‖ ^ (1 + Real.exp r) := by
      unfold w
      rw [zpow_sub₀ hp.ne', norm_div, Tilt.norm_sharp, Tilt.norm_sharp,
        Real.div_rpow (norm_nonneg _) (norm_nonneg _),
        div_mul_div_comm, ← hi, ← hl, eq_div_iff (gauss_pos _ hb).ne']
      exact gauss_ratio x a b tail_one h hs
    have hw : 0 < ‖w‖ := (norm_nonneg w).lt_of_ne' fun hw => by
      rw [hw, Real.zero_rpow (zero_lt_one.trans_le h1).ne', mul_zero] at e
      exact (norm_ne_zero_iff.mpr hx) e
    obtain ⟨n, hn⟩ := (denseRange_denseSeq _).exists_dist_lt w hw
    rw [dist_eq_norm, sub_eq_add_neg] at hn
    have he : ‖w‖ = ‖u n‖ := by
      rw [← norm_neg (u n)]
      exact IsUltrametricDist.norm_eq_of_add_norm_lt_max (hn.trans_le (le_max_left ..))
    rw [he] at hw e
    exact ⟨⟨i-l,n⟩, hw, e⟩
  choose v hv he using step
  have : ¬ Function.Injective v := fun h => not_countable h.countable
  obtain ⟨s, t, e, hne⟩ := Function.not_injective_iff.mp this
  have h1 : ‖u (v t).2‖ = 1 := by
    by_contra h'
    have eq := (he s).symm.trans (he t)
    rw [e] at eq
    exact hne (Real.exp_injective (add_left_cancel ((Real.rpow_right_inj (hv t) h').mp
      (mul_left_cancel₀ (zpow_pos hp _).ne' eq))))
  exact ⟨(v t).1, by simpa only [h1, Real.one_rpow, mul_one] using he t⟩

public theorem unram_of_merZ [Divisors] [Sen.TateH0]
    (x : L) (hm : j x ∈ merZ p) : x ∈ periodUnram p := by
  have hx : IsAlgebraic k (j x) :=
    ((Algebra.IsIntegral.isIntegral x).map (IsScalarTower.toAlgHom k L (BdR p))).isAlgebraic
  refine periodUnram.mem_of_gap p ((mer p).toSubfield.comap (j)) ?_ (algebraic_mer hx hm)
  intro y hy hlt
  have hp := one_lt_p p
  by_cases hz : y = 0
  · rw [hz, norm_zero]; positivity
  obtain ⟨c,d,hd,he⟩ := mer_frac (x := j y) hy
  obtain ⟨i, hi⟩ := integral_norm y hz c d (fun e => hd (by rw [e, map_zero])) he
  rw [hi, ← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp] at hlt
  rw [hi, ← zpow_neg_one, zpow_le_zpow_iff_right₀ hp]
  omega

public theorem unram_of_fraction [Divisors] [Sen.TateH0]
    (x : L) (a b : BSt p) (hb : b ≠ 0)
    (h : j x * algebraMap _ _ b = algebraMap _ _ a) :
    x ∈ periodUnram p := by
  have hb' : algebraMap _ (BdR p) b ≠ 0 := (map_ne_zero_iff _ (st_injective p)).mpr hb
  apply unram_of_merZ
  rw [(eq_div_iff hb').mpr h]
  exact (merZ p).div_mem (st_mem a) (st_mem b)

end OAI.NumberTheory.Langlands.Period.Build
