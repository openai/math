module

public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Manifolds.Boundary
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Manifolds.Bundle.ConnectionExistence
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.SmoothPaths
import OAI.Yamabe.Manifolds.Bundle.TransportDependence
import Mathlib.Tactic.Group

namespace OAI

/-! # Regularity and uniqueness of gauge transporters -/

namespace Yamabe.Gauge

open Yamabe Manifolds Monopole Filter Set Topology TopologicalSpace
open scoped ENat
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [Unparameterized X] [RegularModel X ⊤]
variable [HasBoundaryCharts X ⊤]

section
variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
variable {P : Bundle X G} {A D : Connection X G} {g : X → G} {n : ℕ∞}

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [Unparameterized X] in
private theorem uniq [PreconnectedSpace X]
    (hP : P.Regular 1) (hA : P.SmoothConnection n A)
    (hg : P.SmoothBundleMap P 1 g) (he : P.gauge P g A = A)
    (x : X) (hx : g x = 1) : g = 1 := by
  funext y
  obtain ⟨γ, hγ, h0, h1⟩ := exists_smooth_path ⊤ x y
  have h := Bundle.parallelTransport_gauge hP hP hA hg (hγ.of_le le_top).smoothOn
  rw [he, h0, h1, hx, inv_one, mul_one] at h
  exact mul_right_cancel (h.symm.trans (one_mul _).symm)

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [Unparameterized X] in
private theorem upgrade {x : X}
    (hP : P.Regular ⊤) (hA : P.SmoothConnectionAt n A x) (hD : P.SmoothConnectionAt n D x)
    (hg : P.SmoothBundleMapAt P 1 g x) (he : P.gauge P g A =ᶠ[𝓝 x] D) :
    P.SmoothBundleMapAt P n g x := by
  have hP1 : P.Regular 1 := hP.of_le le_top
  have hPn : P.Regular (n+1) := hP.of_le le_top
  have hs : {y | P.SmoothConnectionAt n A y ∧ P.SmoothConnectionAt n D y ∧ P.SmoothBundleMapAt P 1 g y ∧ P.gauge P g A y = D y} ∈ 𝓝 x :=
    (hA.eventually (hPn x)).and ((hD.eventually (hPn x)).and
      ((hg.eventually (hP1 x) (hP1 x)).and he))
  obtain ⟨s, ho, hx, hsub, γ, hγ, h0, h1, hm, -⟩ :=
    (show BoundaryChartAt ⊤ x from HasBoundaryCharts.chart x).exists_contract hs
  have hu := uniqueDiffOnLeaves_of_isOpen ho
  have hA' : P.SmoothConnectionOn n A s := fun y hy => (hsub hy).1.smoothConnectionWithin hy hu (hP1 y)
  have hD' : P.SmoothConnectionOn n D s := fun y hy => (hsub hy).2.1.smoothConnectionWithin hy hu (hP1 y)
  have hg' : P.SmoothBundleMapOn P 1 g s := fun y hy => (hsub hy).2.2.1.smoothBundleMapWithin
  have he' : EqOn D (P.gaugeWithin P g A s) s := by
    intro y hy
    rw [Bundle.gaugeWithin_of_mem_nhds (ho.mem_nhds hy), (hsub hy).2.2.2]

  let pt (C : Connection X G) (y : X) := P.parallelTransport C (fun t => γ (y,t))
  have hpt {C} (h : P.SmoothConnectionOn n C s) :
      SmoothWithin n (fun y => (P.frame x y)⁻¹ * pt C y) s x := by
    have hmono : s ×ˢ Icc 0 1 ⊆ s ×ˢ (univ : Set ℝ) := fun _ hp => ⟨hp.1, trivial⟩
    have hh := (h.smoothBundleMapOn_parallelTransport (γ := fun y t => γ (y,t)) hu hPn.regularOn
      ((hγ.of_le le_top).mono hmono) (hm.mono_left hmono) x hx).smoothWithin
    refine hh.congr_of_mem ?_ hx
    intro y hy
    dsimp only [pt]
    rw [Bundle.frame_pull, Bundle.frame_pull, h1 _ hx, h1 _ hy, h0 _ hx, h0 _ hy, hP.self, mul_one]

  refine Bundle.SmoothBundleMapWithin.smoothBundleMapAt ?_ (ho.mem_nhds hx)
  change SmoothWithin n (fun y => (P.frame x y)⁻¹ * g y * P.frame x y) s x
  have hc : SmoothWithin n (fun _ => g x) s x := smoothWithin_const
  refine (((hpt hD').gmul hc).gmul (hpt hA').ginv).congr_of_mem ?_ hx
  intro y hy
  have him : MapsTo (fun t : ℝ => (y, t)) (Icc 0 1) (s ×ˢ univ) :=
    fun _ _ => ⟨hy, trivial⟩
  have h : pt D y = g (γ (y,1)) * pt A y * (g (γ (y,0)))⁻¹ :=
    Bundle.parallelTransport_gaugeWithin hu hP1.regularOn hP1.regularOn hA' hg' he'
      ((hγ.of_le le_top).comp (smoothOn_const.prodMk smoothOn_id) him) (hm.comp him)
  rw [h, h1 y hy, h0 y hy]
  group

end

variable {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)]
variable {c d : Configuration X} {u : X → SpinGaugeGroup} {n : ℕ∞}

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [Unparameterized X] [HasBoundaryCharts X ⊤] [Fact (B.Regular ⊤)] in
private theorem combine {x : X} (hu : B.SmoothBundleMapAt B 1 u x)
    (hr : ∀ᶠ y in 𝓝 x, SpinGaugeGroup.rot (u y) = 1)
    (he : B.act B u c x = d x) (α : Connection X SO4) :
    B.gauge B u (joinConn α c.A) x = joinConn α d.A x := by
  refine (Bundle.gaugeWithin_joinConn_fixed (mem_univ x) uniqueDiffOnLeaves_univ rfl hu
    (by rw [nhdsWithin_univ]; exact hr) α c.A).trans ?_
  exact joinConn_congr rfl (congrArg Prod.fst he)

public theorem unique_stabilizer [PreconnectedSpace X] (hc : B.SmoothConfig 0 c)
    (hu : B.SmoothBundleMap B 1 u) (hr : ∀ x, SpinGaugeGroup.rot (u x) = 1)
    (he : B.act B u c = c) (x₀ : X) (hx : u x₀ = 1) :
    u = 1 := by
  have h : B.Regular ⊤ := Fact.out
  have h1 : B.Regular 1 := h.of_le le_top
  obtain ⟨α, hα⟩ := h.rotationBundle.exists_conn
  have hA : B.SmoothConnection 0 (joinConn α c.A) :=
    (Bundle.smoothConnection_joinConn_iff h1).mpr ⟨hα.of_le le_top, hc.A⟩
  exact uniq h1 hA hu
    (funext fun x => combine (hu x) (Eventually.of_forall hr) (congrFun he x) α) x₀ hx

public theorem smooth_transportAt {x : X} (hc : B.SmoothConfigAt n c x) (hd : B.SmoothConfigAt n d x)
    (hu : B.SmoothBundleMapAt B 1 u x)
    (hr : ∀ᶠ y in 𝓝 x, SpinGaugeGroup.rot (u y) = 1)
    (he : B.act B u c =ᶠ[𝓝 x] d) :
    B.SmoothBundleMapAt B n u x := by
  have h : B.Regular ⊤ := Fact.out
  have h1 : B.RegularAt 1 x := h.of_le le_top x
  obtain ⟨α, hα⟩ := h.rotationBundle.exists_conn
  have ha : B.rotationBundle.SmoothConnectionAt n α x := hα.of_le le_top x
  refine upgrade h ((Bundle.smoothConnectionAt_joinConn_iff h1).mpr ⟨ha, hc.A⟩)
    ((Bundle.smoothConnectionAt_joinConn_iff h1).mpr ⟨ha, hd.A⟩) hu ?_
  filter_upwards [hu.eventually h1 h1, eventually_eventually_nhds.mpr hr, he]
    with y hy hry hey
  exact combine hy hry hey α

public theorem smooth_transport (hc : B.SmoothConfig n c) (hd : B.SmoothConfig n d)
    (hu : B.SmoothBundleMap B 1 u) (hr : ∀ x, SpinGaugeGroup.rot (u x) = 1) (he : B.act B u c = d) :
    B.SmoothBundleMap B n u :=
  fun x => smooth_transportAt (hc x) (hd x) (hu x) (Eventually.of_forall hr)
    (Eventually.of_forall (congrFun he))

end Yamabe.Gauge

end OAI
