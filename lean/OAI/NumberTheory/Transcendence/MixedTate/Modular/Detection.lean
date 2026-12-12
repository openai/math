module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Integral
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Exclusion
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Detection by periods

The periods of holomorphic plus antiholomorphic cusp forms
detect both summands (already on loops corresponding to elements
of any common level finite-index subgroup).
We use also that the maximum-principle argument here can be
re-adapted later to prove algebraicity via compactness in more complex
analytic constructions; we give some general-purpose infrastructure on
cusp-chart reduction.

Application: there are no weight-two newforms at level less than five.
We also prove the absolute-to-relative period transport lemma.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane Function.Periodic CongruenceSubgroup Metric
open scoped MatrixGroups ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

variable {f g : ℍ → ℂ} {N w : ℕ} {Γ : Subgroup SL(2, ℤ)}

/-! ### Reduction in cusp charts -/

/-- Relation of chart points under the group action, including centers.
In case of centers we just record the easy case of literal chart change
`γ = s * δ`. We keep the group element explicit to track periods. -/
def ChartMatch (s : SL(2, ℤ)) (γ : SL(2, ℤ)) (w : ℕ) (x : ℂ)
    (δ : SL(2, ℤ)) (N : ℕ) (y : ℂ) : Prop :=
  (γ = s * δ ∧ x = 0 ∧ y = 0) ∨
  ∃ z t : ℍ, γ • z = s • δ • t ∧ x = qParam w z ∧ y = qParam N t

theorem q_surj {h : ℝ} (hh : 0 < h) {x : ℂ} (hx : x ∈ ball 0 1) (hx' : x ≠ 0) :
    ∃ z : ℍ, qParam h z = x :=
  ⟨⟨_, im_invQParam_pos_of_norm_lt_one hh (mem_ball_zero_iff.mp hx) hx'⟩,
    qParam_right_inv hh.ne' hx'⟩

theorem chart_reduction (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hN : 0 < N) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ S : Set SL(2, ℤ), S.Finite ∧
      ∀ γ w x, 0 < w → x ∈ ball 0 1 →
        ∃ δ ∈ S, ∃ y ∈ closedBall 0 r, ∃ s ∈ Γ, ChartMatch s γ w x δ N y := by
  let r := Real.exp (-(Real.pi / N))
  let S := Set.range fun t : SL(2, ℤ) ⧸ Γ => t.out⁻¹
  have decomp (γ : SL(2, ℤ)) : ∃ δ ∈ S, ∃ s ∈ Γ, γ = s * δ := by
    let t : SL(2, ℤ) ⧸ Γ := ↑γ⁻¹
    have h : γ⁻¹⁻¹ * t.out ∈ Γ := QuotientGroup.eq.mp t.out_eq.symm
    rw [inv_inv] at h
    exact ⟨_, ⟨t, rfl⟩, _, h, (mul_inv_cancel_right ..).symm⟩
  refine ⟨r, Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)), S,
    Set.finite_range _, fun γ w x hw hx => ?_⟩
  by_cases hx' : x = 0
  · obtain ⟨δ, hδ, s, hs, e⟩ := decomp γ
    exact ⟨δ, hδ, 0, mem_closedBall_self (Real.exp_pos _).le, s, hs, .inl ⟨e, hx', rfl⟩⟩
  obtain ⟨z, hz⟩ := q_surj (Nat.cast_pos.mpr hw) hx hx'
  obtain ⟨α, hα⟩ := ModularGroup.exists_one_half_le_im_smul z
  obtain ⟨δ, hδ, s, hs, e⟩ := decomp (γ * α⁻¹)
  refine ⟨δ, hδ, _, ?_, s, hs, .inr ⟨z, α • z, ?_, hz.symm, rfl⟩⟩
  · rw [mem_closedBall_zero_iff, norm_qParam]
    apply Real.exp_le_exp.mpr
    rw [← neg_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    change _ * (α • z : ℍ).im ≤ _
    nlinarith [Real.pi_pos]
  · rw [← mul_smul, ← e, mul_smul, inv_smul_smul]

/-! ### Period branches -/

open ModularForm
local notation "k" => (2:ℤ)

/-- Branch of the primitive in a chart, including the appropriate constant. -/
def eBranch (f : ℍ → ℂ) (γ : SL(2, ℤ)) (w : ℕ) (x : ℂ) :=
  diskPrim w (f ∣[k] γ) x + symbol γ f

theorem branch_zero (f : ℍ → ℂ) (γ : SL(2, ℤ)) (w : ℕ) :
    eBranch f γ w 0 = symbol γ f := by simp [eBranch, diskPrim_zero]

variable {γ δ s : SL(2, ℤ)}

theorem branch_analytic (h : WidthOk (f ∣[k] γ) w) :
    AnalyticOnNhd ℂ (eBranch f γ w) (ball 0 1) :=
  h.analytic.add analyticOnNhd_const

theorem branch_eq (hf : Global k f) (h : WidthOk (f ∣[k] γ) w) (z : ℍ) :
    eBranch f γ w (qParam w z) = ePrimitive f (γ • z) := by
  rw [hf.move, h.primitive, eBranch]

theorem branch_change (hf : Global k f) (hin : InvAt k Γ f) (hs : s ∈ Γ)
    (h : WidthOk (f ∣[k] γ) w) (h' : WidthOk (f ∣[k] δ) N)
    {x y : ℂ} (e : ChartMatch s γ w x δ N y) :
    eBranch f γ w x = eBranch f δ N y + symbol s f := by
  rcases e with ⟨rfl, rfl, rfl⟩ | ⟨z, t, e, rfl, rfl⟩
  · rw [branch_zero, branch_zero, hf.mul_period hin hs]
  · rw [branch_eq hf h, branch_eq hf h', e, hf.period hin hs]

theorem chart_width (hf : Global k f) (hin : InvAt k Γ(N) f)
    (hN : 0 < N) (γ : SL(2, ℤ)) : WidthOk (f ∣[k] γ) N :=
  .of_inv (hf.slash_SL γ) (hin.slash_SL γ) hN

/-! ### Detection -/

private theorem exp_const (hf : Global k f) [Γ.FiniteIndex] (hin : InvAt k Γ f)
    (hp : ∀ γ ∈ Γ, (symbol γ f).re = 0) :
    ∃ c, ∀ z, Complex.exp (ePrimitive f z) = c := by
  obtain ⟨N, _, h⟩ := hf.inv
  have hw := chart_width hf h (NeZero.pos N)
  obtain ⟨r, hr, hr', S, hS, red⟩ := chart_reduction Γ (NeZero.pos N)
  let F γ (x : ℂ) := Complex.exp (eBranch f γ N x)
  have an (γ) : AnalyticOnNhd ℂ (F γ) (ball 0 1) :=
    (branch_analytic (hw γ)).cexp
  let T := ⋃ γ ∈ S, F γ '' closedBall 0 r
  have hT : IsCompact T :=
    hS.isCompact_biUnion (fun γ _ => (isCompact_closedBall _ _).image_of_continuousOn
      ((an γ).continuousOn.mono (closedBall_subset_ball hr')))
  have eq (γ) {x : ℂ} (hx : x ∈ ball 0 1) : ∃ b ∈ T, ‖F γ x‖ = ‖b‖ := by
    obtain ⟨δ, hδ, y, hy, s, hs, e⟩ := red γ N x (NeZero.pos N) hx
    refine ⟨F δ y, Set.mem_biUnion hδ ⟨y,hy,rfl⟩, ?_⟩
    simp [F, branch_change hf hin hs (hw γ) (hw δ) e, Complex.norm_exp, hp s hs]
  have ne : T.Nonempty :=
    let ⟨_, hb, _⟩ := eq 1 (mem_ball_self one_pos)
    ⟨_, hb⟩
  obtain ⟨b, hb, max⟩ := hT.exists_isMaxOn ne continuous_norm.continuousOn
  obtain ⟨γ, _, x, hx, rfl⟩ := Set.mem_iUnion₂.mp hb
  have mx : IsMaxOn (norm ∘ F γ) (ball 0 1) x := by
    intro y hy
    obtain ⟨b,hb',e⟩ := eq γ hy
    exact e.le.trans (max hb')
  have const := Complex.eq_const_of_exists_max (an γ).differentiableOn
    (closedBall_subset_ball hr' hx) mx
  refine ⟨F γ x, fun z => ?_⟩
  rw [← smul_inv_smul γ z, ← branch_eq hf (hw γ)]
  exact const ((hw γ).q_mem _)

theorem detect_real (hf : Global k f) [Γ.FiniteIndex] (hin : InvAt k Γ f)
    (hp : ∀ γ ∈ Γ, (symbol γ f).re = 0) : f = 0 := by
  obtain ⟨c, hc⟩ := exp_const hf hin hp
  funext z
  have h := (hf.primitive.deriv z).cexp.unique
    (deriv_congr_upper (hasDerivAt_const _ c) (fun u => by simp [hc]))
  simpa [Real.pi_ne_zero] using h

theorem detect (hf : Global k f) (hg : Global k g) [Γ.FiniteIndex]
    (hi : InvAt k Γ f) (hi' : InvAt k Γ g)
    (hp : ∀ γ ∈ Γ, symbol γ f + conj (symbol γ g) = 0) :
    f = 0 ∧ g = 0 := by
  have e₁ := detect_real (hf.add hg) (hi.add hi') fun γ h => by
    simpa using congrArg Complex.re (hp γ h)
  have e₂ := detect_real ((hf.sub hg).smul (-Complex.I)) ((hi.sub hi').smul (-Complex.I))
    fun γ h => by
      simpa [sub_eq_add_neg] using congrArg Complex.im (hp γ h)
  have e := sub_eq_zero.mp ((smul_eq_zero.mp e₂).resolve_left (by simp))
  subst g
  have e : (2:ℂ) • f = 0 := by rw [two_smul, e₁]
  simpa using e

/-! ### Low levels -/

open ModularGroup Matrix

theorem Global.symbol_upper (hf : Global k f) (γ : SL(2, ℤ)) (h : γ 1 0 = 0) :
    symbol γ f = 0 :=
  hf.eConst_upper (pos_qsl γ) (by rw [qsl_apply, h, Int.cast_zero])

set_option backward.isDefEq.respectTransparency false in
theorem Global.symbol_lower (hf : Global k f) (hin : InvAt k Γ f) {s : ℤ} (h : lower s ∈ Γ) :
    symbol (lower s) f = 0 :=
  hf.stabilizes hin h S (by simp [S, adjugate_fin_two, lower_val])

private theorem shrink {a b : ℤ} (hb : b ≠ 0) (h : b.natAbs < 2*a.natAbs) :
    ∃ u : ℤ, (a+u*b).natAbs < a.natAbs := by
  rcases le_total a 0 with ha|ha <;> rcases le_total b 0 with hb'|hb'
  · exact ⟨-1, by omega⟩
  · exact ⟨1, by omega⟩
  · exact ⟨1, by omega⟩
  · exact ⟨-1, by omega⟩

private def size (γ : SL(2, ℤ)) := (γ 0 0).natAbs + (γ 1 0).natAbs

private theorem bound {a c : ℤ} (hN : N = 3 ∨ N = 4)
    (ha : (N : ℤ) ∣ a - 1) (hc : (N : ℤ) ∣ c) (h : 2*a.natAbs ≤ c.natAbs) :
    (N : ℤ)*a ≠ 0 ∧ ((N : ℤ)*a).natAbs < 2*c.natAbs := by
  rcases hN with rfl|rfl <;> norm_num at * <;> omega

private theorem low (hN : N = 3 ∨ N = 4) (hf : Global k f)
    (hin : InvAt k (Gamma1 N) f) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 N) :
    symbol γ f = 0 := by
  induction γ using (measure size).wf.induction with
  | h γ ih =>
    have step (δ : SL(2, ℤ)) (hm : δ ∈ Gamma1 N) (e : symbol δ f = 0)
        (h : size (δ*γ) < size γ) : symbol γ f = 0 := by
      have e' := ih _ h ((Gamma1 N).mul_mem hm hγ)
      rwa [hf.mul_period hin hm, e, add_zero] at e'
    by_cases hc : γ 1 0 = 0
    · exact hf.symbol_upper γ hc
    rcases lt_or_ge (γ 1 0).natAbs (2 * (γ 0 0).natAbs) with h|h
    · obtain ⟨u, hu⟩ := shrink hc h
      apply step _ (T_zpow_mem _ u) (hf.symbol_upper _ (by rw [coe_T_zpow]; rfl))
      simpa [size, mul_apply, Fin.sum_univ_two, coe_T_zpow]
    · have hb := (Gamma1_mem _ _).mp hγ
      have ha : (N : ℤ) ∣ γ 0 0 - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hb.1, Int.cast_one, sub_self]
      obtain ⟨ne, lt⟩ := bound hN ha ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hb.2.2) h
      obtain ⟨u, hu⟩ := shrink ne lt
      have hm : lower (u*N) ∈ Gamma1 N := lower_mem (dvd_mul_left ..)
      apply step _ hm (hf.symbol_lower hin hm)
      rw [add_comm] at hu
      simpa [size, mul_apply, Fin.sum_univ_two, lower_val, mul_assoc]

theorem low_level (hn : 0 < N) (h : N < 5) (f : Forms N) : ⇑f = 0 := by
  have : NeZero N := ⟨hn.ne'⟩
  obtain ⟨M, hM, hd⟩ : ∃ M, (M = 3 ∨ M = 4) ∧ N ∣ M := by
    by_cases he : N = 3
    · exact ⟨N, .inl he, dvd_rfl⟩
    · exact ⟨4, .inr rfl, by interval_cases N <;> simp_all⟩
  have : NeZero M := ⟨by omega⟩
  have hf := of_gamma1 f
  have hi := (invAt f).mono (gamma1_le hd)
  exact detect_real hf hi (fun γ hγ => by rw [low hM hf hi γ hγ, Complex.zero_re])

theorem Newform.level_ge_five (f : Newform) : 5 ≤ f.level :=
  le_of_not_gt fun h => f.ne_zero (low_level f.positive h f.form)

theorem Orbit.level_ge_five (O : Orbit) : 5 ≤ O.level :=
  Orbit.level_eq O.rep ▸ O.rep.val.level_ge_five

/-! ### Period transport

If Galois applied to periods of a newform yields periods of a cusp form plus
conjugated periods of another, even just for loops at some higher level, then

* The two cusp forms have to be multiples of the expected newforms.
* Transport holds on all symbols.

For the first fact use that all linear slash relations are necessarily
preserved. For the second use Manin's trick.
-/

namespace Transport

open Weight (CarriesRelations Theory two Index)
open Newform (conjQ)

variable [NeZero N] {u v : ℍ → ℂ} {σ : Gal(ℂ/ℚ)}

def At (σ : Gal(ℂ/ℚ)) (f u v : ℍ → ℂ) (γ : SL(2, ℤ)) : Prop :=
  σ (symbol γ f) = symbol γ u + conj (symbol γ v)

theorem At.slash {A : G}
    (hf : Global k f) (hu : Global k u) (hv : Global k v)
    (hi : InvAt k Γ f) (hui : InvAt k Γ u) (hvi : InvAt k Γ v)
    (hA : 0 < A.det.val) (e : A * qsl γ = qsl δ * A) (hδ : δ ∈ Γ)
    (h : At σ f u v δ) :
    At σ (f ∣[k] A) (u ∣[k] A) (v ∣[k] A) γ := by
  rw [At, hf.period_slash hi hA hδ e, hu.period_slash hui hA hδ e, hv.period_slash hvi hA hδ e]
  exact h

theorem At.swap (h : At σ f u v γ) : At (conjQ * σ) f v u γ := by
  unfold At at *
  rw [AlgEquiv.mul_apply, h]
  change conj _ = _
  rw [map_add, starRingEnd_self_apply, add_comm]

theorem carries
    (hf : Global k f) (hu : Global k u) (hv : Global k v)
    (hi : InvAt k Γ(N) f) (hui : InvAt k Γ(N) u) (hvi : InvAt k Γ(N) v)
    (h : ∀ γ ∈ Γ(N), At σ f u v γ) : CarriesRelations 0 σ f u := by
  intro n b A hA he
  change ∑ i, b i • (f ∣[k] A i) = 0 at he
  let F := ∑ i, σ (b i) • (u ∣[k] A i)
  let H := ∑ i, conj (σ (b i)) • (v ∣[k] A i)
  obtain ⟨M, _, hd⟩ := deepen N A
  have hF : Global k F := .sum (fun _ _ => (hu.slash _).smul _)
  have hH : Global k H := .sum (fun _ _ => (hv.slash _).smul _)
  refine (detect (Γ := Γ(M)) hF hH
    (.sum (fun i _ => (hui.slash (hd i)).smul _))
    (.sum (fun i _ => (hvi.slash (hd i)).smul _)) (fun γ hγ => ?_)).1
  have t (i) : At σ (f ∣[k] A i) (u ∣[k] A i) (v ∣[k] A i) γ := by
    obtain ⟨δ,hδ,e⟩ := hd i γ hγ
    exact (h δ hδ).slash hf hu hv hi hui hvi (hA i) e hδ
  rw [← map_zero σ, ← (symbol γ).map_zero, ← he]
  unfold At at t
  simp only [F, H, map_sum, map_smul, smul_eq_mul, map_mul, starRingEnd_self_apply, t,
    mul_add, Finset.sum_add_distrib]

theorem multiple [Theory] (f : Newform) (hN : f.level ∣ N)
    (u v : Forms N) (h : ∀ γ ∈ Gamma1 N, At σ f u v γ) :
    ∃ a : ℂ, ⇑u = a • (f.gal σ : ℍ → ℂ) := by
  obtain ⟨F,rfl⟩ := two.surjective f
  let le := gamma_le_gamma1 N
  have rel := carries (two F).global (of_gamma1 u) (of_gamma1 v)
    ((invAt _).mono (le.trans (gamma1_le hN)))
    ((invAt _).mono le) ((invAt _).mono le) (fun γ hγ => h _ (le hγ))
  rw [Weight.gal_two]
  exact Theory.containment σ F u rel

variable {p : ℕ}

omit [NeZero N] in
theorem manin_piece (i : Index p) (hp : p.Prime) (hc : (p : ZMod N) = 1)
    (γ : SL(2, ℤ)) :
    ∃ δ ∈ Gamma1 N, ∀ f : Newform, f.level ∣ N →
      symbol γ (f ∣[k] i.mat) = symbol γ f + symbol δ f := by
  obtain ⟨δ, hδ, a, b, d, hd, e⟩ := i.endpoint hp hc γ
  refine ⟨δ, hδ, fun f hN => ?_⟩
  have c : eConst i.mat f = 0 := f.global.eConst_B i.pos_q _
  have t := congrArg (fun A => eConst A f) e
  rw [f.global.eConst_mul i.det_pos, c, add_zero, ← map_mul, f.global.eConst_mul (pos_qsl _),
    (f.global.slash _).eConst_B hd, zero_add, eConst_symbol, eConst_symbol,
    f.global.mul_period (invAt _) (gamma1_le hN hδ)] at t
  exact t

omit [NeZero N] in
theorem cast_one (f : Newform) (hN : f.level ∣ N) (hc : (p : ZMod N) = 1) :
    (p : ZMod f.level) = 1 := by
  simpa only [map_natCast, map_one] using congrArg (ZMod.castHom hN (ZMod f.level)) hc

omit [NeZero N] in
theorem manin (hp : p.Prime) (hc : (p : ZMod N) = 1) (γ : SL(2, ℤ)) :
    ∃ δ : Index p → SL(2, ℤ), (∀ i, δ i ∈ Gamma1 N) ∧
      ∀ f : Newform, f.level ∣ N →
        (f.a p - (p + 1)) * symbol γ f = ∑ i, symbol (δ i) f := by
  choose δ hδ t using fun i => manin_piece i hp hc γ
  refine ⟨δ, hδ, fun f hN => ?_⟩
  have e : f.a p • (f : ℍ → ℂ) = ∑ i : Index p, ⇑f ∣[k] i.mat :=
    ((two.symm f).op_eq hp.pos).symm.trans (Weight.op_mod_one _ _ hp (cast_one f hN hc) f)
  have t' := congrArg (symbol γ) e
  simp only [map_smul, smul_eq_mul, map_sum, fun i => t i f hN, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Weight.index_card hp, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at t'
  rw [sub_mul, t', add_sub_cancel_left]

open GaloisTheory

variable [GaloisTheory]

theorem extend_all (f : Newform) (hN : f.level ∣ N) (a b : ℂ)
    (h : ∀ γ ∈ Gamma1 N, σ (symbol γ f) =
      a * symbol γ (f.gal σ) + b * conj (symbol γ (f.gal σ).bar)) (γ : SL(2, ℤ)) :
    σ (symbol γ f) = a * symbol γ (f.gal σ) + b * conj (symbol γ (f.gal σ).bar) := by
  obtain ⟨p, _, hp, hc⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := N) isUnit_one 0
  obtain ⟨δ,hδ,t⟩ := manin hp hc γ
  have h1 : (f.gal σ).level ∣ N := by rwa [gal_level]
  have h2 : (f.gal σ).bar.level ∣ N := by rwa [Newform.bar, gal_level]
  have ne : (f.gal σ).a p ≠ p + 1 := by
    have cp : p.Coprime (f.gal σ).level := by
      rw [← ZMod.isUnit_iff_coprime, cast_one _ h1 hc]
      exact isUnit_one
    exact (two.symm _).prime_ne hp cp
  have e := congrArg σ (t f hN)
  rw [map_mul, map_sub, ← gal_a, map_add, map_natCast, map_one, map_sum] at e
  simp_rw [fun i => h _ (hδ i)] at e
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, ← t _ h1,
    ← t _ h2, map_mul, map_sub, Newform.bar_a, starRingEnd_self_apply, map_add, map_natCast, map_one] at e
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  rw [e]; ring

/-- Absolute period transport implies relative, with the forms on the
right determined up to scalars. -/
theorem symbols [Theory] (σ : Gal(ℂ/ℚ)) (f : Newform) (hN : f.level ∣ N) (u v : Forms N)
    (h : ∀ γ ∈ Gamma1 N, σ (symbol γ f) = symbol γ u + conj (symbol γ v)) :
    ∃ a b : ℂ, ∀ γ, σ (symbol γ f) = a * symbol γ (f.gal σ) + b * conj (symbol γ (f.gal σ).bar) := by
  obtain ⟨a, ha⟩ := multiple f hN u v h
  obtain ⟨b, hb⟩ := multiple f hN v u (fun γ hγ => At.swap (h γ hγ))
  rw [Newform.gal_mul] at hb
  refine ⟨a, conj b, extend_all f hN a _ (fun γ hγ => ?_)⟩
  rw [h _ hγ, ha, hb, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul]
  rfl

end Transport

end OAI.NumberTheory.Transcendence.MixedTate.Modular
