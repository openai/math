module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Basic
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Expansion properties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm Derivative
open scoped MatrixGroups Real Manifold Topology

def theta : Derivation ℂ (PowerSeries ℂ) (PowerSeries ℂ) :=
  (X : PowerSeries ℂ) • derivative (R := ℂ)

lemma coeff_theta (s : PowerSeries ℂ) (n : ℕ) : coeff n (theta s) = n * coeff n s := by
  change coeff n (X * derivative (R := ℂ) s) = _
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

namespace Shows
variable {h : ℝ} {s t : PowerSeries ℂ} {f g : ℍ → ℂ}

lemma unique (hf : Shows h s f) (hg : Shows h s g) : f = g :=
  funext fun z => (hf z).unique (hg z)

lemma bounded (hf : Shows h s f) (hh : 0 < h) : IsBoundedAtImInfty f :=
  isBoundedAtImInfty_of_hasSum_qExpansion (c := fun n => coeff n s) hh hf

open Filter
local notation "qp" => Function.Periodic.qParam

private lemma diff_aux (hf : Shows h s f) (hh : 0 < h) (z : ℍ) :
    DifferentiableAt ℂ (f ∘ ofComplex) (z:ℂ) ∧
    HasSum (fun n => coeff n ((h:ℂ)⁻¹ • theta s) * qp h z ^ n) (D f z) := by
  let y := (z:ℂ).im / 2
  let w : ℍ := ⟨⟨0, y⟩, half_pos z.im_pos⟩
  let F (n : ℕ) (u : ℂ) := coeff n s * qp h u ^ n
  have hs : Summable fun n => ‖F n w‖ := (hf w).summable.norm
  let U : Set ℂ := {u | y < u.im}
  have op : IsOpen U := isOpen_lt continuous_const continuous_im
  have zu : (z:ℂ) ∈ U := half_lt_self z.im_pos
  have bd (n) (u) (hu : u ∈ U) : ‖F n u‖ ≤ ‖F n w‖ := by
    simp only [F, norm_mul, norm_pow, Function.Periodic.norm_qParam]
    simp only [neg_mul]
    gcongr
    exact le_of_lt hu
  have qd (u : ℂ) : HasDerivAt (qp h) (qp h u * (2*π*I/h)) u := by
    simpa only [Function.Periodic.qParam, mul_one] using!
      (((hasDerivAt_id' u).const_mul (2*π*I)).div_const (h:ℂ)).cexp
  have d (n) : DifferentiableOn ℂ (F n) U := fun u _ =>
    (((qd u).differentiableAt.pow n).const_mul _).differentiableWithinAt
  have e : f ∘ ofComplex =ᶠ[𝓝 (z:ℂ)] fun u => ∑' n, F n u := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with u hu
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hu]
    exact (hf ⟨u, hu⟩).tsum_eq.symm
  refine ⟨((differentiableOn_tsum_of_summable_norm hs d op bd).differentiableAt
    (op.mem_nhds zu)).congr_of_eventuallyEq e, ?_⟩
  rw [normalizedDerivOfComplex, e.deriv_eq]
  refine ((hasSum_deriv_of_summable_norm hs d op bd zu).mul_left _).congr_fun ?_
  intro n
  dsimp [F]
  rw [(((qd z).fun_pow _).const_mul _).deriv, coeff_theta]
  cases n with
  | zero => simp
  | succ n =>
      rw [pow_succ, Nat.succ_sub_one]
      field_simp

lemma holomorphic (hf : Shows h s f) (hh : 0 < h) : MDiff f :=
  fun z => UpperHalfPlane.mdifferentiableAt_iff.mpr (hf.diff_aux hh z).1

lemma diff (hf : Shows h s f) (hh : 0 < h) :
    Shows h ((h:ℂ)⁻¹ • theta s) (D f) :=
  fun z => (hf.diff_aux hh z).2

lemma diff_one (hf : Shows 1 s f) : Shows 1 (theta s) (D f) := by
  simpa using hf.diff one_pos

lemma series_unique (hf : Shows h s f) (ht : Shows h t f) (hh : 0 < h) : s = t := by
  have hz : Shows h (s - t) 0 := by simpa using hf.sub ht
  have e {x : PowerSeries ℂ} (hx : Shows h x 0) : x = qExpansion h 0 := by
    ext n
    exact qExpansion_coeff_unique (0 : ModularForm Γ(1) 0) (c := fun m => coeff m x) hh
      (analyticAt_cuspFunction_zero (f := 0) hh (fun _ => rfl) (hx.holomorphic hh) (hx.bounded hh)) hx n
  exact sub_eq_zero.mp ((e hz).trans (e (Shows.zero h)).symm)

end Shows

section Forms
variable {G H : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {N : ℕ}

def weaken (f : ModularForm G k) (h : H ≤ G) : ModularForm H k where
  toFun := f
  slash_action_eq' γ hγ := SlashInvariantForm.slash_action_eqn f γ (h hγ)
  holo' := ModularFormClass.holo f
  bdd_at_cusps' := fun hc => ModularFormClass.bdd_at_cusps f (hc.mono h)

def slashGamma (f : ModularForm Γ(N) k) (γ : SL(2, ℤ)) : ModularForm Γ(N) k :=
  weaken (translate f γ) (by
    rintro _ ⟨x, hx, rfl⟩
    rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
    exact ⟨_, (Gamma_normal N).conj_mem x hx γ, by rw [map_mul, map_mul, map_inv]; rfl⟩)

lemma coe_slashGamma (f : ModularForm Γ(N) k) (γ : SL(2, ℤ)) :
    ⇑(slashGamma f γ) = ⇑f ∣[k] γ := rfl

lemma shows_qExpansion [Fact (IsCusp OnePoint.infty G)] (f : ModularForm G k)
    {h : ℝ} (hh : 0 < h) (hp : h ∈ G.strictPeriods) : Shows h (qExpansion h f) f :=
  UpperHalfPlane.hasSum_qExpansion hh
    (SlashInvariantFormClass.periodic_comp_ofComplex f hp)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)

lemma shows_Gamma [NeZero N] (f : ModularForm Γ(N) k) : Shows N (qExpansion N f) f :=
  shows_qExpansion f (Nat.cast_pos.mpr (NeZero.pos N)) (by simp)

end Forms

end OAI.NumberTheory.RankCircuits.XL.Quasi
