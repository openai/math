module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Base
public import OAI.NumberTheory.Langlands.Period.Classic.Limits
public import OAI.NumberTheory.Langlands.Period.Closure

import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Rocks.Extension
import OAI.ArithmeticGeometry.Langlands.FF.Build.Mu

/-!
# Positive crystalline periods to integral quotient

Target `seal` supplies the homomorphism underlying the manuscript's
reduction to integral readings of period columns, for P7 two:p:rank.

No parameters for period rings; as in `../../../Period/Classic/Dictionary`,
this closure uses our canonical rings.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Rocks

open ArithmeticGeometry.Langlands

open Period Period.Classic
open scoped FF.Canonical Canonical

@[expose] public section

variable (p : ℕ) [Fact p.Prime]

/-- A_cris as a subset of B_dR⁺; see `PD` in `../../../Period/Classic/Dictionary`. -/
def InAcris (x : BdRPlus p) : Prop :=
  ∃ f : ℕ → Q p, Classic.Cauchy f ∧
    WeakLimit (fun n => deRham.map p (f n)) x

structure Certificate where
  -- S = Seam p; B = S[1/p].
  B : Type
  [ring : CommRing B]
  [zAlg : Algebra ℤ_[p] B]
  [qAlg : Algebra ℚ_[p] B]
  [tow : IsScalarTower ℤ_[p] ℚ_[p] B]
  j : Seam p →ₐ[ℤ_[p]] B
  injective : Function.Injective j
  clear (x : B) : ∃ n : ℕ, (p : B) ^ n * x ∈ Set.range j

  -- Specialization B_cris⁺ → B.
  ω : plus p →ₐ[ℚ_[p]] B
  assoc : Associated (j (toSeam p (mu p))) (ω (tplus p))

  -- Clearing access from B_cris⁺ to B_cris.
  plus_injective : Function.Injective (C.ofPlus p)
  plus_clear (x : C p) : ∃ n : ℕ, (C.ofPlus p (tplus p)) ^ n * x ∈ (C.ofPlus p).range

  -- Dictionary. B_cris⁺ = A_cris[1/p] in B_dR⁺.
  embed_injective : Function.Injective (embedPlus p)
  compatible (x) : algebraMap _ _ (embedPlus p x) = C.embed p (C.ofPlus p x)
  image : (embedPlus p).range = Algebra.adjoin ℚ_[p] {x | InAcris p x}

  -- Restricts A_cris → S; extends quotient of A_inf.
  integral (x : plus p) (h : InAcris p (embedPlus p x)) : ω x ∈ Set.range j
  quotient (a : AinfC p) :
    InAcris p (BdRPlus.ofAinf p a) ∧
    ∃ x, embedPlus p x = BdRPlus.ofAinf p a ∧ ω x = j (toSeam p a)

  -- Explicit congruence rule on limits.
  q : Q p →ₐ[ℚ_[p]] B
  q_of (a : AinfC p) : q (Witt.Laurent.of a) = j (toSeam p a)
  reduce (f) (h : Classic.Cauchy f) (x)
      (e : WeakLimit (fun i => deRham.map p (f i)) (embedPlus p x)) (n : ℕ) :
    ∃ y, ω x - q (f n) = (p : B) ^ n * j y
  sep (x : B) (h : ∀ n : ℕ, ∃ y, x = (p : B) ^ n * j y) : x = 0

  t : embedPlus p (tplus p) = BdRPlus.t p
  t_integral : InAcris p (BdRPlus.t p)
  t_unit : ∃ u : (Seam p)ˣ, ω (tplus p) = j (toSeam p (mu p) * u)

end

variable (p : ℕ) [Fact p.Prime]

private def spec : plus p →ₐ[ℚ_[p]] RationalSeam p :=
  (specialize p).comp (plus p).val

/-! ## Specializing t -/

section

local notation "M" => FF.mu p (Cp p) tail
local notation "T" => FF.t p (Cp p) tail

open FF.Build
open FF.B (gauss_eq_of_sub_lt norm_plusTail gauss_mul gauss_nonneg)

private lemma inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (gtOne p)

private lemma one_mem : (1 : ℝ) ∈ tail := le_refl (1 : ℝ)

private lemma tval : (tplus p).val = T := FF.res_t _

private lemma leading : ‖T‖ = ‖M‖ := by
  rw [norm_plusTail, norm_plusTail]
  exact gauss_eq_of_sub_lt _ _ (gauss_t_sub_lt one_mem (inv_lt p))

private lemma norm_t : ‖T‖ ≤ (p : ℝ)⁻¹ := by
  rw [leading, mu_eq, norm_plusTail, gauss_mul]
  refine (mul_le_of_le_one_right (gauss_nonneg ..) ((gauss_rho_le one_mem).trans ?_)).trans
    ((gauss_xi_le one_mem).trans ?_)
  · rw [Real.rpow_one]
    exact max_le (pExpRadius_lt_one p).le (inv_lt p).le
  · rw [Real.rpow_one, max_self]

private lemma t_acris : (tplus p).val ∈ Acris p := by
  have h : ‖(p : ℚ_[p])⁻¹ • T‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Padic.norm_p, inv_mul_le_one₀ (inv_pos.mpr (pos p))]
    exact norm_t p
  have ht := phi_small h
  rw [phi, map_smul, FF.phi_t, zpow_one, inv_smul_smul₀ (Classic.ne p)] at ht
  exact (tval p).symm ▸ ht

private lemma mu_val :
    specialize p M = j p (toSeam p (mu p)) := by
  have h : incl p (Witt.Laurent.of (mu p)) = M := by
    rw [incl, mu, FF.B.ofLaurent_of, map_sub, FF.B.ofWitt_teichmuller,
      map_one, FF.mu, FF.eps_cp]
  rw [← h, specialize_incl, q_of]

-- The log/leading-term estimate before specialization yields a unit
-- whose value and inverse are both integral for the annular norm. Hence
-- it specializes to a unit of S (not just a unit after inverting p).
private lemma t_unit :
    ∃ v : (Seam p)ˣ, spec p (tplus p) = j p (toSeam p (mu p) * v) := by
  have ha : Associated M T := associated_mu_t (fun _ h => (inv_lt p).trans_le h)
  obtain ⟨u, hu⟩ := ha
  have nu : ‖(u : W p)‖ = 1 := by
    apply mul_left_cancel₀ (show ‖M‖ ≠ 0 from norm_ne_zero_iff.mpr mu_ne)
    rw [← norm_mul, hu, leading, mul_one]
  have nu' : ‖(↑u⁻¹ : W p)‖ = 1 := by
    have e := norm_mul (u : W p) (↑u⁻¹ : W p)
    rwa [nu, one_mul, Units.mul_inv, norm_one, eq_comm] at e
  obtain ⟨v, hv⟩ := specialize_unit u nu.le nu'.le
  refine ⟨v, ?_⟩
  change specialize p (tplus p).val = _
  rw [tval, ← hu, map_mul, hv, mu_val, map_mul]

end

/-! ## Dictionary -/

variable {p}
open Filter Topology

private lemma lift_limit {f : ℕ → Q p} (hf : Classic.Cauchy f)
    {x} (e : WeakLimit (fun i => deRham.map p (f i)) x) :
    ∃ y : plus p, embedPlus p y = x ∧
      Tendsto (fun i => incl p (f i)) atTop (𝓝 y.val) := by
  obtain ⟨z, hz⟩ := hf.exists_limit
  have za : z ∈ Acris p := ⟨f, hf, hz⟩
  let y : plus p := ⟨z, plus_of_mem za⟩
  exact ⟨y, (Classic.limit f y hz).unique e, hz⟩

private lemma from_limit {f : ℕ → Q p} (hf : Classic.Cauchy f)
    {x} (e : WeakLimit (fun i => deRham.map p (f i)) (embedPlus p x)) :
    Tendsto (fun i => incl p (f i)) atTop (𝓝 x.val) := by
  obtain ⟨_, he, lim⟩ := lift_limit hf e
  rwa [← embedPlus_injective p he]

private lemma inAcris_of {x : plus p} (hx : x.val ∈ Acris p) :
    InAcris p (embedPlus p x) := by
  obtain ⟨f, hf, e⟩ := hx
  exact ⟨f, hf, Classic.limit f x e⟩

private lemma image :
    (embedPlus p).range = Algebra.adjoin ℚ_[p] {x | InAcris p x} := by
  let g := (BdRPlus.ofCircle p).comp (resCircle p)
  apply le_antisymm
  · have s : plus p ≤ (Algebra.adjoin ℚ_[p] {x | InAcris p x}).comap g := by
      refine Algebra.adjoin_le fun z hz => ?_
      let x : plus p := ⟨z, plus_of_mem hz⟩
      change embedPlus p x ∈ Algebra.adjoin ℚ_[p] {x | InAcris p x}
      exact Algebra.subset_adjoin (inAcris_of (x := x) hz)
    rintro _ ⟨x, rfl⟩
    exact s x.property
  · refine Algebra.adjoin_le ?_
    rintro x ⟨f, hf, e⟩
    obtain ⟨y, hy, -⟩ := lift_limit hf e
    exact ⟨y, hy⟩

private lemma quotient (a : AinfC p) :
    InAcris p (BdRPlus.ofAinf p a) ∧
    ∃ x, embedPlus p x = BdRPlus.ofAinf p a ∧ spec p x = j p (toSeam p a) := by
  have ha := (ofBound a).incl_mem
  let x : plus p := ⟨_, plus_of_mem ha⟩
  have e : embedPlus p x = BdRPlus.ofAinf p a := by
    change BdRPlus.ofCircle p (resCircle p (incl p (Witt.Laurent.of a))) = _
    rw [resCircle, incl, FF.B.res_ofLaurent, BdRPlus.ofAinf_apply]
    rfl
  rw [← e]
  exact ⟨inAcris_of ha, x, rfl, (specialize_incl _).trans (q_of a)⟩

variable (p)

/-- The specialization map used in two:p:rank, with dictionary. -/
public theorem «seal» : Nonempty (Certificate p) := by
  refine ⟨{
    B := RationalSeam p
    j := j p
    injective := j_injective
    clear := clear
    ω := spec p
    assoc := ?_
    plus_injective := C.ofPlus_injective p
    plus_clear := ?_
    embed_injective := embedPlus_injective p
    compatible := embedPlus_map
    image := image
    integral := ?_
    quotient := quotient
    q := q p
    q_of := q_of
    reduce := fun f hf _ e => specialize_congr f hf _ (from_limit hf e)
    sep := sep
    t := embed_tplus
    t_integral := ?_
    t_unit := t_unit p
  }⟩
  · obtain ⟨v, hv⟩ := t_unit p
    exact hv.symm ▸ Associated.map (j p) ⟨v, rfl⟩
  · intro x
    rw [C.u_eq]
    exact C.clears x
  · rintro x ⟨f, hf, e⟩
    have hx : x.val ∈ Acris p := ⟨f, hf, from_limit hf e⟩
    exact specialize_acris hx
  · rw [← embed_tplus]
    exact inAcris_of (t_acris p)

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Rocks
