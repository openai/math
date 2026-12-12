module

public import OAI.NumberTheory.Transcendence.Curves.Cover.Tame
public import OAI.NumberTheory.Transcendence.Curves.Cover.Different
public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHPV

/-!
# First comparison for finite covers of the punctured line

We show the integral map injective using tameness, and surjective
using the irregularity bound from `Different` (and `FreeCover`).
For tameness, the point is that an analytic primitive of a tame
differential has moderate growth under meromorphic approaches. We
apply the radial-growth result for estimates on derivatives of a
vector-valued multivalued function by adjoining a suitable term to
absorb arbitrary moderately growing derivative bounds.
-/

@[expose] public section
noncomputable section

open Filter Topology Asymptotics OAI.NumberTheory.Transcendence.Curves OAI.NumberTheory.Transcendence.MumfordTate.M.RH

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

variable {S : Finset ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma moderate_branch_of_moderate_deriv
    {a : ℂ} {x : U S} {y : ℂ → U S} {f : ∀ z, πpath x (y z) → E}
    {g : ℂ → ℝ} (hg : Moderate g a)
    (h : ∀ᶠ z in 𝓝[≠] a, ContinuousAt y z ∧ ∀ p : πpath x (y z), ∃ d,
      HasDerivAt (fun w => f w (p.trans (direct (y z) (y w)))) d z ∧
      ‖z - a‖ * ‖d‖ ≤ g z) :
    ∃ p : ∀ z, πpath x (y z), Moderate (fun z => f z (p z)) a := by
  obtain ⟨n,hn⟩ := hg
  obtain ⟨C,hC⟩ := hn.bound
  let t : ℤ := -n
  refine (moderate_branch (K := max C ‖(t : ℂ)‖)
    (f := fun z p => (f z p, (z - a) ^ t)) (a := a) ?_).imp (fun _ hp =>
    hp.of_isBigO (.of_bound 1 (.of_forall fun z => by
      rw [one_mul, Prod.norm_def]; exact le_max_left ..)))
  filter_upwards [h, hC, self_mem_nhdsWithin] with z hh hc hz
  refine ⟨hh.1, fun p => ?_⟩
  obtain ⟨d,hd,hd'⟩ := hh.2 p
  have hnz := sub_ne_zero.mpr hz
  have hD := (hasDerivAt_zpow t _ (.inl hnz)).comp (h := fun z => z - a) z
    ((hasDerivAt_id' z).sub_const a)
  rw [mul_one] at hD
  refine ⟨_, hd.prodMk hD, ?_⟩
  rw [Prod.norm_def, mul_max_of_nonneg _ _ (norm_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show ‖(z - a) ^ t‖ ≤ _ from le_max_right ..)
    ((norm_nonneg _).trans (le_max_right ..)))
  apply max_le
  · rw [inv_pow, ← zpow_natCast, ← zpow_neg] at hc
    exact hd'.trans ((le_abs_self _).trans (hc.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))))
  change ‖z - a‖ * ‖(t : ℂ) * (z - a) ^ (t - 1)‖ ≤ _
  rw [← norm_mul, mul_left_comm, ← zpow_one_add₀ hnz, add_sub_cancel, norm_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH

namespace OAI.NumberTheory.Transcendence.Curves

lemma TameFn.of_deriv {S : Finset ℂ} {X : Type} [TopologicalSpace X]
    {p : X → U S} (hp : FinCovering p) {f g : X → ℂ}
    (hg : TameFn (Subtype.val ∘ p) g)
    (hd : ∀ (s : ℂ → X) (z : ℂ), ContinuousAt s z →
      AnalyticAt ℂ ((Subtype.val ∘ p) ∘ s) z →
      AnalyticAt ℂ (f ∘ s) z ∧ HasDerivAt (f ∘ s)
        (g (s z) * deriv ((Subtype.val ∘ p) ∘ s) z) z) :
    TameFn (Subtype.val ∘ p) f := by
  refine ⟨fun hs h => (hd _ _ hs h).1, fun {s a} hy => ?_⟩
  let y := p ∘ s
  let b := Subtype.val ∘ y
  change MeromorphicAt b a at hy
  have hne (z) : Nonempty (Pfiber p (y z)) := ⟨⟨s z, rfl⟩⟩
  have := hp.finite
  choose x hx using fun z => Finite.exists_max fun i : Pfiber p (y z) => ‖g i‖
  have mg : Moderate (fun z => g (x z)) a := hg.growth (s := fun z => (x z).val) <| by
    convert! hy using 1; exact funext fun z => congrArg Subtype.val (x z).property
  have m := (Moderate.of_continuousAt (a := a)
    ((continuousAt_id.sub_const a).norm)).mul
    (mg.norm.mul (Moderate.of_meromorphicAt hy.deriv).norm)
  let T := Covering.action hp.covering
  let := Fintype.ofFinite (Pfiber p (y a))
  let F (z) (q : πpath (y a) (y z)) (i) := f (T.act q i)
  suffices ∃ q : ∀ z, πpath (y a) (y z), Moderate (fun z => F z (q z)) a by
    obtain ⟨q,hq⟩ := this
    refine hq.of_isBigO (.of_bound 1 (.of_forall fun z => ?_))
    rw [one_mul]
    simpa only [F, Equiv.apply_symm_apply] using!
      norm_le_pi_norm (F z (q z)) ((T.act (q z)).symm ⟨s z, rfl⟩)
  apply moderate_branch_of_moderate_deriv m
  filter_upwards [hy.eventually_analyticAt] with z hz
  have cy : ContinuousAt y z := tendsto_subtype_rng.mpr hz.continuousAt
  refine ⟨cy, fun q => ⟨fun i => g (T.act q i) * deriv b z, hasDerivAt_pi.mpr (fun i => ?_), ?_⟩⟩
  · simp_rw [F, T.act_trans]
    let r w := (T.act (direct (y z) (y w)) (T.act q i)).val
    have rz : r z = T.act q i := by simp [r]
    have cr : ContinuousAt r z := by
      rw [ContinuousAt, rz]
      exact (hp.covering.tendsto_monodromy_direct _).comp cy
    have he := hd r z cr
    rw [rz, show (Subtype.val ∘ p) ∘ r = b from
      funext fun w => congrArg Subtype.val (T.act (direct _ (y w)) (T.act q i)).property] at he
    exact (he hz).2
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hx ..) (norm_nonneg _)

namespace Cover

open Analytic KaehlerDifferential

variable {L : Line ℂ} (A : Cover L)
local notation "ι" => RingHom.id ℂ

lemma primitive_tame (a : A) {f : A.Pt ι → ℂ} {hf : ∀ p, HolAt f p}
    (h : OneForm.d f hf = oneForm ι (A.ω a)) : TameFn A.z f := by
  refine TameFn.of_deriv (A.proj_finCovering ι) (A.tame_eval ι a) fun s z hs hz => ?_
  have h2 : HolAt s z := (A.regAt_z_iff hs).mp (holAt_iff.mpr hz)
  have han := ((hf _).comp h2).analyticAt
  refine ⟨han, ?_⟩
  have hd := han.differentiableAt.hasDerivAt
  rw [← OneForm.d_eval f hf h2, h, ω_apply, oneForm_eval_smul, oneForm_eval_D _ h2] at hd
  exact hd

section

variable {k : Type} [Field k] {M : Line k} (B : Cover M) (σ : k →+* ℂ)

theorem oneForm_ω_eval (a : B) (x : B.Pt σ) :
    (oneForm σ (B.ω a)).eval (B.chart σ x).symm (B.z x) = x a := by
  have hz := B.z_mem_chart_target σ x
  rw [ω_apply, oneForm_eval_smul, oneForm_eval_D _ ((B.chart σ x).symm.regAt hz),
    chart_symm_z]
  have h : (fun t => (B.chart σ x).symm t B.t) =ᶠ[𝓝 (B.z x)] id :=
    ((B.chart σ x).open_target.eventually_mem hz).mono fun _ ht => B.z_chart_symm σ x ht
  rw [h.deriv_eq, deriv_id, mul_one]

theorem oneForm_injective : Function.Injective (oneForm σ (A := B)) := by
  rintro s t h
  obtain ⟨a,rfl⟩ := B.ω.surjective s
  obtain ⟨b,rfl⟩ := B.ω.surjective t
  exact congrArg B.ω (B.pt_ext σ fun p => by rw [← oneForm_ω_eval, h, oneForm_ω_eval])

end

variable [IsAnalyticCurve (A.Pt ι)] [ConnectedSpace (A.Pt ι)] (x : A.Pt ι)

theorem integral_injective : Function.Injective (HdR.integral x) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  obtain ⟨s, rfl⟩ := classOf_surjective _ _ c
  obtain ⟨a, rfl⟩ := A.ω.surjective s
  obtain ⟨f, hf, he⟩ := exists_primitive x (oneForm ι (A.ω a))
    (fun γ => DFunLike.congr_fun hc γ)
  obtain ⟨b, hb⟩ := A.algebraize (A.primitive_tame _ he)
  obtain rfl := funext hb
  rw [classOf_eq_zero]
  exact ⟨b, A.oneForm_injective ι (by rw [oneForm_D]; exact he)⟩

theorem integral_bijective [FreeCover] : Function.Bijective (HdR.integral x) := by
  obtain ⟨hf, he⟩ := FreeCover.loopChar A ι x
  have := Module.Finite.of_injective _ (A.integral_injective x)
  refine ⟨A.integral_injective x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective (A.integral_injective x)) ?_)
    ).mp (A.integral_injective x)⟩
  have := x.toRingHom.domain_nontrivial
  let f := (classOf ℂ A).comp (A.ω.toLinearMap.restrictScalars ℂ)
  have h := A.irregularity_le _ (L.mem_poles ι) f fun a ha => by
    obtain ⟨b,hb⟩ := (classOf_eq_zero (A.ω a)).mp ha
    exact ⟨b, A.ω.injective (by rw [ω_δ, hb])⟩
  rw [mul_sub, mul_one, ← Nat.cast_mul] at h
  omega

end Cover

theorem PerfectCover.assemblyStep [FreeCover] : PerfectCover where
  bijective := fun B _ _ x => B.integral_bijective x

end OAI.NumberTheory.Transcendence.Curves
