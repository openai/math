module

public import OAI.Yamabe.Elliptic.LargeMassScaling
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Elliptic.SobolevOperatorDef
import OAI.Yamabe.Elliptic.SobolevOperator
import OAI.Yamabe.Elliptic.FirstOrderBasic
import OAI.Yamabe.Manifolds.Bundle.SobolevSections
import OAI.Yamabe.Sobolev.MixedTrace
import OAI.Yamabe.Manifolds.Bundle.SobolevFamilies
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.BumpExistence

namespace OAI

/-!
## Transfer of a local solution

Suppose our operators outside and inside a chart are intertwined (in chosen frames).
From uniform right inverses for the second-order operator on the chart model we get a
local solver: operators G(t) : H^m → H^(m+2) right inverting t + D'D near a given point,
and tending to zero in operator norm H^m → H^(m+1).
-/

public noncomputable section
namespace Yamabe.Elliptic.LargeMass

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Manifolds Filter Topology TopologicalSpace

open Sobolev

theorem high_one (m : ℕ) [HighOrder m] : 1 + 4 ≤ (m : ℕ∞) := by
  exact_mod_cast (show 1 + 4 ≤ m from Nat.le_trans (by decide) (high_order m))

sobModels X E
sobModels Y F
variable [CompactSpace X] [CompactSpace Y]
variable {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {P : VectorBundle X V} {Q : VectorBundle X W}
    {D : (X → V) → X → W} {D' : (X → W) → X → V}
    {σ : X → (E →L[ℝ] ℝ) → V → W} {σ' : X → (E →L[ℝ] ℝ) → W → V}

/-- The principal operator `D'D`. -/
abbrev second (m : ℕ) (P : VectorBundle X V) (Q : VectorBundle X W)
    (D : (X → V) → X → W) (D' : (X → W) → X → V) :
    P.SobolevSections (m+2) →L[ℝ] P.SobolevSections m :=
  (sobolevOperator m Q P D').comp (sobolevOperator (m+1) P Q D)

/-- Local solution near x. `L` will be D'D. -/
@[expose] def LocalSolved {m : ℕ} (L : P.SobolevSections (m+2) →L[ℝ] P.SobolevSections m) (x : X) : Prop :=
  ∃ s ∈ 𝓝 x, SolvesOn (P.lower (m+2) m) L (P.lower (m+2) (m+1))
    (fun u v => ∀ y ∈ s, u y = v y)

include E

private theorem uniform_solves {m : ℕ} [HighOrder m] (hP : P.Regular ⊤)
    {L : P.SobolevSections (m+2) →L[ℝ] P.SobolevSections m} (h : Uniform (P.lower _ _) L) :
    SolvesOn (P.lower (m+2) m) L (P.lower (m+2) (m+1)) Eq := by
  apply h.solver _ (P.lower (m+1) m)
  · exact P.injective_lower hP (by omega)
  · exact P.compact_lower hP (by omega)
  · refine DFunLike.ext _ _ fun u => HilbertSections.ext fun x => ?_
    rw [ContinuousLinearMap.comp_apply, P.lower_apply hP (by omega),
        P.lower_apply hP (by omega), P.lower_apply hP (by omega)]

include F

/-- Pullback across the chart, followed by a cutoff, as a CLM at any high level. -/
private theorem pull {R : VectorBundle Y V} (hP : P.Regular ⊤) (hR : R.Regular ⊤)
    {x} {φ : X → Y} (hφ : LocalDiffeomorphismAt ⊤ φ x) :
    ∃ a : X → V →L[ℝ] V,
      (∀ᶠ y in 𝓝 x, ∀ v, a y v = P.frame x y ((R.frame (φ x) (φ y)).symm v)) ∧
      ∀ m : ℕ, ∀ [HighOrder m], ∃ T : R.SobolevSections m →L[ℝ] P.SobolevSections m,
        ∀ u y, T u y = a y (u (φ y)) := by
  let s := {y | LocalDiffeomorphismAt ⊤ φ y ∧ P.SmoothFrameAt ⊤ (P.frame x) y ∧ R.SmoothFrameAt ⊤ (R.frame (φ x)) (φ y)}
  have hs : s ∈ 𝓝 x := hφ.eventually.and ((hP x).eventually_frame.and
    (hφ.smoothAt.continuousAt.eventually (hR (φ x)).eventually_frame))
  obtain ⟨b, hb, hbs, he, -⟩ := HasSmoothBumps.bump (n := ⊤) hs
  let k y := (P.frame x y).toContinuousLinearMap.comp
    (R.frame (φ x) (φ y)).symm.toContinuousLinearMap
  let a y := b y • k y
  refine ⟨a, ?_, ?_⟩
  · filter_upwards [he] with y hy v
    change b y • k y v = _
    rw [hy, one_smul]
    rfl
  intro m hm
  have hm' (u : R.SobolevSections m) : P.SobolevSection m (fun y => a y (u (φ y))) := by
    refine (P.sob_iff hP).mpr ?_
    intro y
    by_cases hy : y ∈ tsupport b
    · obtain ⟨hφy, hf, hg⟩ := hbs hy
      have hlocal := (R.sob_iff hR).mp u.property (φ y)
      have hunframed := (Bundle.MixedSectionWithin.frame (hg.of_le le_top)).mp hlocal
      have hcomp := hunframed.pull hφy.smoothAt (hφy.of_le le_top).diff_bijective.2
      change P.MixedSection ⊤ m (fun (_ : ℝ) p =>
        b p • P.frame x p ((R.frame (φ x) (φ p)).symm (u (φ p)))) 0 y
      apply Bundle.MixedSectionWithin.smul (MixedRegularityWithin.space (hb.smoothAt.of_le le_top))
      apply (Bundle.MixedSectionWithin.frame (hf.of_le le_top)).mpr
      simp only [ContinuousLinearEquiv.symm_apply_apply]
      exact hcomp
    · apply Bundle.MixedSection.congr Bundle.MixedSectionWithin.zero
      have hbz := notMem_tsupport_iff_eventuallyEq.mp hy
      filter_upwards [(continuous_snd.tendsto ((0 : ℝ), y)).eventually hbz] with z hz
      change b z.2 • k z.2 (u (φ z.2)) = 0
      change b z.2 = 0 at hz
      rw [hz, zero_smul]
  exact ⟨HilbertSections.lift (fun y => (a y).comp (HilbertSections.eval (φ y))) hm', fun _ _ => rfl⟩

local notation "P₀" => (1 : VectorBundle Y V)
local notation "Q₀" => (1 : VectorBundle Y W)

variable {D₀ : (Y → V) → Y → W} {D₀' : (Y → W) → Y → V}
  {τ : Y → (F →L[ℝ] ℝ) → V → W} {τ' : Y → (F →L[ℝ] ℝ) → W → V}
  {φ : X → Y} {x : X} {c : ℝ}

private theorem intertwine_sobolev (m : ℕ) [HighOrder m]
    (h : FirstOrder P Q D σ) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (h₀ : FirstOrder P₀ Q₀ D₀ τ)
    (he : Intertwines P Q x φ c D D₀) :
    ∀ᶠ y in 𝓝 x, ∀ (u : P.SobolevSections (m+1)) (u₀ : (P₀).SobolevSections (m+1)),
      (∀ᶠ p in 𝓝 y, u p = P.frame x p (u₀ (φ p))) →
      sobolevOperator m P Q D u y = Q.frame x y (c • sobolevOperator m P₀ Q₀ D₀ u₀ (φ y)) := by
  filter_upwards [he] with y hy u u₀ hu
  rw [h.sobolevOperator_apply hP hQ, h₀.sobolevOperator_apply Bundle.regular_one Bundle.regular_one]
  have hk := high_one (m+1)
  have hu₁ := u.property.smoothSection hP hk y
  have hu₀ := u₀.property.smoothSection Bundle.regular_one hk (φ y)
  exact (h.congr hu₁ hu).trans (hy u₀.val hu₀)

private theorem intertwine_second (m : ℕ) [HighOrder m]
    (h : FirstOrder P Q D σ) (h' : FirstOrder Q P D' σ')
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (h₀ : FirstOrder P₀ Q₀ D₀ τ) (h₀' : FirstOrder Q₀ P₀ D₀' τ')
    (he : Intertwines P Q x φ c D D₀) (he' : Intertwines Q P x φ c D' D₀') :
    ∀ᶠ y in 𝓝 x, ∀ (t : ℝ) (u : P.SobolevSections (m+2)) (u₀ : (P₀).SobolevSections (m+2)),
      (∀ᶠ p in 𝓝 y, u p = P.frame x p (u₀ (φ p))) →
      (t • P.lower (m+2) m + second m P Q D D') u y =
        P.frame x y ((t • (P₀).lower (m+2) m + c^2 • second m P₀ Q₀ D₀ D₀') u₀ (φ y)) := by
  filter_upwards [(intertwine_sobolev (m+1) h hP hQ h₀ he).eventually_nhds,
                   intertwine_sobolev m h' hQ hP h₀' he'] with y hy hy' t u u₀ hu
  change t • P.lower _ _ u y + sobolevOperator m Q P D' (sobolevOperator (m+1) P Q D u) y =
    P.frame x y (t • (P₀).lower _ _ u₀ (φ y) + c^2 • second m _ _ _ _ u₀ (φ y))
  rw [map_add, map_smul, P.lower_apply hP (by omega), (P₀).lower_apply Bundle.regular_one (by omega),
    hu.self_of_nhds]
  congr 1
  let v₀ := sobolevOperator (m+1) P₀ Q₀ D₀ u₀
  rw [hy' _ (c • v₀)]
  · rw [map_smul (sobolevOperator m Q₀ P₀ D₀'), sq, ← smul_smul]
    rfl
  · filter_upwards [hy, hu.eventually_nhds] with p hp hpu
    exact hp u u₀ hpu

/-- If the model problem in a chart has uniform right inverses, we can solve locally. -/
theorem transfer (m : ℕ) [HighOrder m]
    (h : FirstOrder P Q D σ) (h' : FirstOrder Q P D' σ')
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (h₀ : FirstOrder P₀ Q₀ D₀ τ) (h₀' : FirstOrder Q₀ P₀ D₀' τ')
    (hφ : LocalDiffeomorphismAt ⊤ φ x) (hc : c ≠ 0)
    (he : Intertwines P Q x φ c D D₀) (he' : Intertwines Q P x φ c D' D₀')
    (hu : Uniform ((P₀).lower (m+2) m) (second m P₀ Q₀ D₀ D₀')) :
    LocalSolved (second m P Q D D') x := by
  obtain ⟨a, ha, ha'⟩ := pull hP (R := P₀) Bundle.regular_one hφ
  obtain ⟨A, hA⟩ := ha' (m+2)
  obtain ⟨A', hA'⟩ := ha' (m+1)
  obtain ⟨ψ, hψ⟩ := hφ
  obtain ⟨b, hb, hb'⟩ := pull (P := P₀) Bundle.regular_one hP hψ.symm.localDiffeomorphismAt
  obtain ⟨B, hB⟩ := hb' m

  -- Near x there is no effect from either cutoff, and we have the intertwining
  -- identity. Choose a neighborhood on which to solve.
  have hnear := (intertwine_second m h h' hP hQ h₀ h₀' he he').and
    (ha.eventually_nhds.and ((hψ.smoothAt.continuousAt.eventually hb).and hψ.left))

  have hmodel := uniform_solves Bundle.regular_one (hu.rescale (sq_pos_of_ne_zero hc))
  refine ⟨_, hnear, hmodel.transfer B A A' ?_ ?_⟩
  · intro u
    apply HilbertSections.ext
    intro y
    rw [P.lower_apply hP (by omega), hA, hA', (P₀).lower_apply Bundle.regular_one (by omega)]
  · intro t f u hu y hy
    obtain ⟨hyi, hya, hyb, hyψ⟩ := hy
    rw [hyi t _ u]
    · rw [hu, hB, hyb, hψ.left.self_of_nhds, hyψ]
      exact (P.frame x y).apply_symm_apply (f y)
    · filter_upwards [hya] with p hp
      rw [hA, hp]
      rfl

end Yamabe.Elliptic.LargeMass

end

end OAI
