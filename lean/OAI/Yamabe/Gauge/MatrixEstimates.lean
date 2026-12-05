module

public import OAI.Yamabe.Monopole.Pullback
import OAI.Yamabe.Manifolds.Bundle.ConnectionTransport
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

namespace Yamabe.Gauge.Proper

open Monopole Manifolds Filter Topology
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [RegularModel X ⊤]
variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

private theorem pot_gauge
    {P : Bundle X G} {s : Set X} {x : X} {g k : X → G}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 1 s x) (hg : P.SmoothBundleMapWithin P 1 g s x)
    (hk : P.SmoothFrameWithin 1 k s x)
    (A : Connection X G) :
    P.potentialWithin k (P.gaugeWithin P g A s) s x =
      (1 : Bundle X G).gaugeWithin 1 (k⁻¹ * g * k) (P.potentialWithin k A s) s x := by
  have hgk : P.SmoothFrameWithin 1 (g * k) s x := hg.act hk
  rw [Bundle.potentialWithin_change hx hs hP hgk hk, ← mul_assoc]
  exact Bundle.gaugeWithin_congr_right (Bundle.potentialWithin_gaugeWithin hx hs hP hP hg hk A)

private theorem gauge_push {H : Type} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    (ρ : G →G H) {s : Set X} {x : X} (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    {g : X → G} (hg : SmoothWithin 1 g s x) (A : Connection X G) :
    (1 : Bundle X H).gaugeWithin 1 (ρ ∘ g) (Connection.push ρ A) s x =
      Connection.push ρ ((1 : Bundle X G).gaugeWithin 1 g A s) x := by
  simpa only [Bundle.push_one] using Bundle.gaugeWithin_push ρ hx hs ((Bundle.smoothFrameWithin_one.mpr hg).smoothBundleMapWithin) A

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem matrix_deriv {s : Set X} {x : X}
    {g : X → V ≃L[ℝ] V} (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hg : SmoothWithin 1 g s x)
    (A : VectorConnection X V) (v : TangentFiber X) :
    let M := fun y => (g y).toContinuousLinearMap
    let B := (1 : VectorBundle X V).gaugeWithin 1 g A s
    diffWithin M s x v = (M x).comp (A x v) - (B x v).comp (M x) := by
  intro M B
  have h : ((1 : VectorBundle X V).hom (1 : VectorBundle X V)).covariantDerivativeWithin (A.hom B) M s x = 0 :=
    Bundle.covariantDerivativeWithin_gaugeWithin_eq_zero hx hs rfl rfl (Bundle.smoothFrameWithin_one.mpr hg).smoothBundleMapWithin
  rw [← sub_eq_zero, sub_eq_add_neg, neg_sub]
  exact DFunLike.congr_fun h v

private theorem matrix_deriv_push
    (ρ : G →G (V ≃L[ℝ] V))
    {s : Set X} {x : X} (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    {g : X → G} (hg : SmoothWithin 1 g s x) (A : Connection X G) (v : TangentFiber X) :
    let M := fun y => (ρ (g y)).toContinuousLinearMap
    let B := (1 : Bundle X G).gaugeWithin 1 g A s
    diffWithin M s x v =
      (M x).comp (ρ.dLie (A x v)) - (ρ.dLie (B x v)).comp (M x) := by
  have hg' : SmoothWithin 1 (ρ ∘ g) s x := (ρ.smooth.of_le le_top).comp_smoothWithin hg
  have hz := matrix_deriv hx hs hg' (Connection.push ρ A) v
  dsimp only at hz
  rw [gauge_push ρ hx hs hg A] at hz
  exact hz

omit [TopologicalSpace X] [Space X] [LieGroup G] [CompleteSpace V] in
private theorem framed_matrix
    (ρ : G →G (V ≃L[ℝ] V)) (B : Bundle X G)
    (x y : X) (g : G) :
    (((B.push ρ).hom (B.push ρ)).frame x y).symm ((ρ g).toContinuousLinearMap) =
      (ρ ((B.frame x y)⁻¹ * g * B.frame x y)).toContinuousLinearMap := by
  rw [map_mul, map_mul, map_inv]
  rfl

omit [LieGroup G] [CompleteSpace V] in
public theorem matrix_reg (ρ : G →G (V ≃L[ℝ] V))
    {B : Bundle X G} {g : X → G} {n : ℕ∞} (hg : B.SmoothBundleMap B n g) :
    ((B.push ρ).hom (B.push ρ)).SmoothSection n
      (fun x => (ρ (g x)).toContinuousLinearMap) := by
  intro x
  have h := (ρ.smooth.of_le le_top).comp_smoothWithin (hg.smoothBundleMapWithin (x := x) (s := Set.univ)).smoothWithin
  unfold Bundle.SmoothSectionAt Bundle.SmoothSectionWithin
  simp only [framed_matrix]
  exact h.cle_coe

variable {s : Set X} {x : X} {g : X → SpinGaugeGroup}

omit [RegularModel X ⊤] in
private theorem proj_conn (A : Connection X GaugeGroup) :
    Connection.push AdjointGaugeGroup.proj A = A := by
  unfold Connection.push
  rw [AdjointGaugeGroup.dLie_proj]
  rfl

private theorem adj_vert
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hg : SmoothWithin 1 g s x)
    (hr : ∀ y ∈ s, SpinGaugeGroup.rot (g y) = 1) (A : Connection X AdjointGaugeGroup) :
    (1 : Bundle X AdjointGaugeGroup).gaugeWithin 1 (SpinGaugeGroup.adj ∘ g) A s x =
      (1 : Bundle X GaugeGroup).gaugeWithin 1 (SpinGaugeGroup.vert ∘ g) A s x := by
  have he : SpinGaugeGroup.adj ∘ g =ᶠ[𝓝[s] x] AdjointGaugeGroup.proj ∘ SpinGaugeGroup.vert ∘ g := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [Function.comp_apply, ← SpinGaugeGroup.adj_gauge, SpinGaugeGroup.gauge_vert_of_rot_eq_one (hr y hy)]
  have hv : SmoothWithin 1 (SpinGaugeGroup.vert ∘ g) s x := (SpinGaugeGroup.smooth_vert.of_le le_top).comp_smoothWithin hg
  rw [Bundle.gaugeWithin_congr hx he rfl]
  simpa only [proj_conn] using gauge_push AdjointGaugeGroup.proj hx hs hv A

omit [RegularModel X ⊤] in
private theorem act_triv (c : Configuration X) :
    ((1 : Bundle X SpinGaugeGroup).actWithin 1 g c s).A =
      (1 : Bundle X AdjointGaugeGroup).gaugeWithin 1 (SpinGaugeGroup.adj ∘ g) c.A s := by
  unfold Bundle.actWithin Bundle.adjointGaugeBundle
  rw [Bundle.push_one]
  rfl

private theorem derivative
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hg : SmoothWithin 1 g s x)
    (hr : ∀ y ∈ s, SpinGaugeGroup.rot (g y) = 1) (A : Connection X AdjointGaugeGroup) (v : TangentFiber X) :
    let M := fun y => (SpinGaugeGroup.pos (g y)).toContinuousLinearMap
    let B := (1 : Bundle X AdjointGaugeGroup).gaugeWithin 1 (SpinGaugeGroup.adj ∘ g) A s
    diffWithin M s x v =
      (M x).comp (Spinor.gauge.dLie (A x v)) -
      (Spinor.gauge.dLie (B x v)).comp (M x) := by
  intro M
  have he : Set.EqOn M
      (fun y => (Spinor.gauge ((SpinGaugeGroup.vert ∘ g) y)).toContinuousLinearMap) s := fun y hy =>
    congrArg ContinuousLinearEquiv.toContinuousLinearMap (SpinGaugeGroup.pos_of_rot_eq_one (hr y hy))
  dsimp only
  rw [diffWithin_congr_on hx he, he hx, adj_vert hs hx hg hr]
  exact matrix_deriv_push _ hx hs ((SpinGaugeGroup.smooth_vert.of_le le_top).comp_smoothWithin hg) A v

public theorem _root_.OAI.Yamabe.Gauge.actW_A_trivial {s : Set X} {x : X} {g : X → SpinGaugeGroup}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hg : SmoothOn 1 g s)
    (hr : ∀ y ∈ s, SpinGaugeGroup.rot (g y) = 1) (c : Configuration X) (v : TangentFiber X) :
    ((1 : Bundle X SpinGaugeGroup).actWithin 1 g c s).A x v =
      Lie.Ad GaugeGroup (SpinGaugeGroup.vert (g x)) (c.A x v) +
      Lie.logDerivativeWithin (fun y => (SpinGaugeGroup.vert (g y))⁻¹) s x v := by
  rw [act_triv, adj_vert hs hx (hg _ hx) hr, Bundle.one_gaugeWithin]
  rfl

public theorem _root_.OAI.Yamabe.Gauge.diffWithin_matrix {s : Set X} {x : X} {g : X → SpinGaugeGroup}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hg : SmoothOn 1 g s)
    (hr : ∀ y ∈ s, SpinGaugeGroup.rot (g y) = 1) (c : Configuration X) (v : TangentFiber X) :
    let M := fun y => (SpinGaugeGroup.pos (g y)).toContinuousLinearMap
    let d := (1 : Bundle X SpinGaugeGroup).actWithin 1 g c s
    diffWithin M s x v =
      (M x).comp (Spinor.gauge.dLie (c.A x v)) -
      (Spinor.gauge.dLie (d.A x v)).comp (M x) := by
  dsimp only
  rw [act_triv]
  exact derivative hs hx (hg _ hx) hr c.A v

public theorem framed_derivative [Unparameterized X]
    {B : Bundle X SpinGaugeGroup} {c d : Configuration X} {y : X}
    (hB : B.Regular 1) (hf : B.SmoothFrameAt 1 (B.frame x) y)
    (hg : B.SmoothBundleMapAt B 1 g y) (hr : ∀ z, SpinGaugeGroup.rot (g z) = 1)
    (he : B.act B g c = d) (v : TangentFiber X) :
    let V := B.push SpinGaugeGroup.pos
    let M := fun z => ((V.hom V).frame x z).symm ((SpinGaugeGroup.pos (g z)).toContinuousLinearMap)
    diff M y v =
      (M y).comp (Spinor.gauge.dLie (B.adjointGaugeBundle.potential (B.adjointGaugeBundle.frame x) c.A y v)) -
      (Spinor.gauge.dLie (B.adjointGaugeBundle.potential (B.adjointGaugeBundle.frame x) d.A y v)).comp (M y) := by
  let k := (B.frame x)⁻¹ * g * B.frame x
  have hk : SmoothWithin 1 k Set.univ y := Bundle.SmoothBundleMapWithin.coord hg hf hf
  have hr' : ∀ z ∈ Set.univ, SpinGaugeGroup.rot (k z) = 1 := by
    intro z _
    simp [k, hr]
  have hd : B.adjointGaugeBundle.potential (B.adjointGaugeBundle.frame x) d.A y =
      (1 : Bundle X AdjointGaugeGroup).gaugeWithin 1 (SpinGaugeGroup.adj ∘ k)
        (B.adjointGaugeBundle.potential (B.adjointGaugeBundle.frame x) c.A) Set.univ y := by
    have hh : SpinGaugeGroup.adj ∘ k = (SpinGaugeGroup.adj ∘ B.frame x)⁻¹ * (SpinGaugeGroup.adj ∘ g) * (SpinGaugeGroup.adj ∘ B.frame x) := by
      funext z
      simp [k]
    rw [hh, ← he]
    exact pot_gauge (Set.mem_univ _) uniqueDiffOnLeaves_univ (hB.push SpinGaugeGroup.adj).regularWithin
      (hg.push SpinGaugeGroup.adj) (hf.push SpinGaugeGroup.adj) c.A
  simp only [framed_matrix, hd]
  exact derivative uniqueDiffOnLeaves_univ (Set.mem_univ _) hk hr' _ v

end Yamabe.Gauge.Proper

end OAI
