module

public import OAI.Yamabe.Manifolds.Bundle.ParallelTransport
public import OAI.Yamabe.Manifolds.Bundle.TransportLaws
public import OAI.Yamabe.Manifolds.Lie.LogDerivative
public import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
public import Mathlib.Topology.Covering.Basic

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8

public section

/-! # Transport in trivial bundles: raw equality and generic lemmas -/

namespace Yamabe.Localization.Holonomy.Transport
open scoped Yamabe.NormedInstances
open Manifolds Set

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

theorem parallel_congr
    (P : Bundle X G) {A A' : Connection X G} {s : Set X} {f : X → G} (he : EqOn A A' s) :
    P.Parallel A f s → P.Parallel A' f s := by
  intro hp
  refine ⟨hp.smoothFrameOn, fun x hx => ?_⟩
  rw [← hp.potential x hx]
  dsimp only [Bundle.potentialWithin, Bundle.gaugeWithin]
  rw [he hx]

/-- In a trivial bundle, transport depends only on the restriction
of the connection to tangent directions along the path. No regularity needed. -/
theorem pt_congr
    {A : Connection X G} {A' : Connection Y G}
    {γ : ℝ → X} {γ' : ℝ → Y}
    (he : ∀ t ∈ Icc (0:ℝ) 1,
      A (γ t) (diffWithin γ (Icc 0 1) t 1) =
      A' (γ' t) (diffWithin γ' (Icc 0 1) t 1)) :
    (1 : Bundle X G).parallelTransport A γ = (1 : Bundle Y G).parallelTransport A' γ' := by
  have eq : EqOn (Connection.pullWithin γ (Icc 0 1) A) (Connection.pullWithin γ' (Icc 0 1) A') (Icc 0 1) := by
    intro t ht
    ext
    exact he t ht
  have eqh : (fun f => (1 : Bundle X G).Horizontal A γ f (Icc 0 1)) =
      (fun f => (1 : Bundle Y G).Horizontal A' γ' f (Icc 0 1)) :=
    funext fun f => propext ⟨parallel_congr 1 eq, parallel_congr 1 eq.symm⟩
  simp only [Bundle.parallelTransport, Bundle.parallelTransportAlong, uIcc_of_le zero_le_one]
  simp only [congrFun eqh]

end Yamabe.Localization.Holonomy.Transport

/-! # Trivial-bundle parallel transport: constant potential and repeated loop -/

namespace Yamabe.Localization.Holonomy.Transport
open scoped Yamabe.NormedInstances
open Manifolds Set

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

theorem ud01 : UniqueDiffOnLeaves (Icc (0 : ℝ) 1) := by
  rw [← uIcc_of_le zero_le_one]
  exact Bundle.uniqueDiffOnLeaves_seg zero_ne_one

variable {A : Connection X G} {γ : ℝ → X}

open scoped LieCharts in
theorem pt_exp (ξ : Lie G)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, A (γ t) (diffWithin γ (Icc 0 1) t 1) = ξ) :
    (1 : Bundle X G).parallelTransport A γ = Lie.exp G (-ξ) := by
  let j : ℝ → G := fun t => Lie.exp G (t • ξ)
  have hj : Smooth 1 j := ((Lie.smooth_exp G).of_le le_top).comp (smooth_id.smul_const ξ)
  have hh : (1 : Bundle X G).Horizontal A γ j⁻¹ (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine (Bundle.one_parallel_iff ud01).mpr ⟨hj.ginv.smoothOn, ?_⟩
    rw [inv_inv]
    intro t ht
    rw [show Lie.logDerivativeWithin j _ t = Lie.logDerivative j t from diffWithin_eq_diff ht ud01 hj.smoothAt]
    ext
    rw [Lie.logDerivative_exp_smul_apply, one_smul]
    exact (hv t ht).symm
  rw [Bundle.parallelTransport, Bundle.parallelTransportAlong_of_horizontal Bundle.regularOn_one hh]
  simp [j, Lie.exp_neg]

variable [RegularModel X 1]

theorem pt_repeat {P : Bundle X G}
    (hj : P.AdmissiblePath A γ univ)
    (hp : Function.Periodic γ 1) (n : ℤ) :
    P.parallelTransport A (γ ∘ fun t => (n:ℝ) * t) = P.parallelTransport A γ ^ n := by
  let T := P.parallelTransportAlong A γ
  have add (x : ℝ) : T 0 (x + 1) = T 0 x * T 0 1 := by
    have e : γ ∘ (fun t => t + 1) = γ := funext hp
    have h := hj.parallelTransportAlong_comp (a := 0) (b := x) convex_univ
      (r := fun t => t + 1) (smooth_id.add smooth_const).smoothOn (mapsTo_univ ..)
    rw [e, zero_add] at h
    dsimp [T]
    rw [h]
    exact (hj.parallelTransportAlong_trans convex_univ trivial trivial trivial).symm
  rw [hj.parallelTransport_comp convex_univ (r := fun t => (n:ℝ) * t)
    (smooth_const.mul smooth_id).smoothOn (mapsTo_univ ..), mul_zero, mul_one]
  change T 0 n = T 0 1 ^ n
  induction n using Int.induction_on with
  | zero => simp [T]
  | succ n ih => rw [Int.cast_add, Int.cast_one, add, ih, zpow_add, zpow_one]
  | pred n ih =>
    apply mul_right_cancel (b := T 0 1)
    rw [← add, Int.cast_sub, Int.cast_one, sub_add_cancel, ih, zpow_sub, zpow_one]
    simp

end Yamabe.Localization.Holonomy.Transport

/-! # Transport through covering projections -/

namespace Yamabe.Localization.Holonomy.Transport
open scoped Yamabe.NormedInstances
open Manifolds Set

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [RegularModel X ⊤]
variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
variable {H : Type} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]

local notation "I" => Icc (0 : ℝ) 1
theorem zero01 : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
theorem one01 : (1 : ℝ) ∈ I := right_mem_Icc.mpr zero_le_one

variable {γ : ℝ → X}

theorem so_PTseg {A : Connection X G}
    (h : (1 : Bundle X G).AdmissiblePath A γ I) :
    SmoothOn 1 ((1 : Bundle X G).parallelTransportAlong A γ 0) I :=
  Bundle.smoothFrameOn_one.mp (h.horizontal (convex_Icc ..) ud01 zero01).smoothFrameOn

theorem pt_push (p : G →G H)
    {A : Connection X G} {B : Connection X H}
    (h : (1 : Bundle X G).AdmissiblePath A γ I) (he : Connection.push p A = B) :
    p ((1 : Bundle X G).parallelTransport A γ) = (1 : Bundle X H).parallelTransport B γ := by
  rw [← h.parallelTransport_push p, Bundle.push_one, he]

open Bundle in
/-- The gauge formula after lifting through a covering projection.

Rather than differentiate the lift itself, compare projections on every subpath.
`l` identifies the Lie-algebra scales at connection level. -/
theorem pt_cover (p : G →G H) (hp : IsCoveringMap p)
    {s : Set X} (hs : UniqueDiffOnLeaves s)
    (l : Connection X H → Connection X G)
    (hl : ∀ A, Connection.push p (l A) = A)
    (hco : ∀ A, (1 : Bundle X H).SmoothConnectionOn 0 A s → (1 : Bundle X G).SmoothConnectionOn 0 (l A) s)
    {A : Connection X H}
    (hA : (1 : Bundle X H).SmoothConnectionOn 0 A s)
    (hγ : SmoothOn 1 γ I) (hm : MapsTo γ I s)
    {u : X → H} (hu : SmoothOn 1 u s)
    {g : ℝ → G} (hg : ContinuousOn g I)
    (he : ∀ t ∈ I, p (g t) = u (γ t)) :
    (1 : Bundle X G).parallelTransport (l ((1 : Bundle X H).gaugeWithin 1 u A s)) γ =
      g 1 * (1 : Bundle X G).parallelTransport (l A) γ * (g 0)⁻¹ := by
  let B := (1 : Bundle X H).gaugeWithin 1 u A s
  have ho := (smoothFrameOn_one.mpr hu).smoothBundleMapOn
  have hB : (1 : Bundle X H).SmoothConnectionOn 0 B s :=
    hA.gaugeWithin hs regularOn_one regularOn_one (by simpa using ho)
  have ja := (hco _ hA).admissiblePath hs regularOn_one hγ hm
  have jb := (hco _ hB).admissiblePath hs regularOn_one hγ hm
  refine hp.eqOn_of_comp_eqOn isPreconnected_Icc (so_PTseg jb).continuousOn
    ((hg.mul (so_PTseg ja).continuousOn).mul continuousOn_const) ?_ zero01 ?_ one01
  · intro t ht
    dsimp only [Function.comp_apply, Pi.mul_apply]
    rw [map_mul, map_mul, map_inv, he t ht, he 0 zero01,
        ← ja.parallelTransportAlong_push (convex_Icc ..) zero01 ht p,
        ← jb.parallelTransportAlong_push (convex_Icc ..) zero01 ht p,
        push_one, hl, hl]
    have hs' := (convex_Icc (0:ℝ) 1).ordConnected.uIcc_subset zero01 ht
    exact parallelTransportAlong_gaugeWithin hs regularOn_one regularOn_one hA ho (fun _ _ => rfl)
      (hγ.mono hs') (fun _ hx => hm (hs' hx))
  · simp

end Yamabe.Localization.Holonomy.Transport

end

end

end OAI
