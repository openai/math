module

public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.LaplacianProduct
import OAI.Yamabe.Manifolds.LaplacianLocality
import OAI.Yamabe.Manifolds.Bundle.ConnectionTransport
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.SmoothVariants

namespace OAI

/-!
# Parallel bundle maps commute with Laplacian and divergence
-/

public section
noncomputable section
open Filter Set Topology
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

variable {X E V : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : VectorBundle X V} {g : Riemannian X} {A : VectorConnection X V} {s : Set X} {x : X}

/-! ## Parallel bundle maps -/

section Bundle
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Q : VectorBundle X W} {B : VectorConnection X W} {L : X → V →L[ℝ] W}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
@[aos A] theorem Bundle.covariantDivergenceWithin_parallel
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin 1 s x) (hQ : Q.RegularWithin 1 s x)
    (hL : (P.hom Q).SmoothSectionWithin 1 L s x)
    (hd : (P.hom Q).covariantDerivativeWithin (A.hom B) L s x = 0)
    {α : X → E →L[ℝ] V} (hα : ((tangentBundle X).hom P).SmoothSectionWithin 1 α s x) :
    Q.covariantDivergenceWithin g B (fun x => L x ∘L α x) s x =
      L x (P.covariantDivergenceWithin g A α s x) := by
  rw [Bundle.covariantDivergenceWithin_comp A hs hx hP hQ hL hα, hd]
  simp

omit [FiniteDimensional ℝ W] in
theorem Bundle.laplacianWithin_parallel
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin 2 s x) (hQ : Q.RegularWithin 1 s x)
    (hA : P.SmoothConnectionWithin 1 A s x) (hL : (P.hom Q).SmoothSectionWithin 1 L s x)
    (hd : (P.hom Q).covariantDerivativeWithin (A.hom B) L s =ᶠ[𝓝[s] x] 0)
    {v : X → V} (hv : P.SmoothSectionWithin 2 v s x) :
    Q.laplacianWithin g B (fun x => L x (v x)) s x = L x (P.laplacianWithin g A v s x) := by
  have h12 : (1 : ℕ∞) ≤ 2 := by decide
  have hP1 := hP.of_le h12
  unfold Bundle.laplacianWithin
  rw [← Bundle.covariantDivergenceWithin_parallel hs hx hP1 hQ hL (hd.eq_of_nhdsWithin hx)
    (hA.covariantDerivativeWithin hx hs hP hv)]
  refine Bundle.covariantDivergenceWithin_congr hx .rfl rfl ?_
  filter_upwards [eventually_mem_nhdsWithin, hP1.eventually, hQ.eventually,
    hL.eventually (hP1.hom hQ), hd, (hv.of_le h12).eventually hP1]
    with y hy hPy hQy hLy hdy hvy
  ext u
  rw [Bundle.covariantDerivativeWithin_apply hy hs hPy.self hQy.self hLy hvy A B u, hdy]
  simp

omit [FiniteDimensional ℝ W] in
theorem Bundle.laplacian_parallel
    (hP : P.RegularAt 2 x) (hQ : Q.RegularAt 1 x)
    (hA : P.SmoothConnectionAt 1 A x) (hL : (P.hom Q).SmoothSectionAt 1 L x)
    (hd : (P.hom Q).covariantDerivative (A.hom B) L =ᶠ[𝓝 x] 0)
    {v : X → V} (hv : P.SmoothSectionAt 2 v x) :
    Q.laplacian g B (fun x => L x (v x)) x = L x (P.laplacian g A v x) :=
  Bundle.laplacianWithin_parallel uniqueDiffOnLeaves_univ (mem_univ _) hP hQ hA hL
    (hd.filter_mono nhdsWithin_le_nhds) hv

/-! ## Intertwiners -/

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {U : Bundle X G}
  {ρ : G →G (V ≃L[ℝ] V)} {τ : G →G (W ≃L[ℝ] W)}

@[aos A] theorem Bundle.laplacianWithin_intertwine
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hU : U.RegularWithin 2 s x)
    {K : Connection X G} (hK : U.SmoothConnectionWithin 1 K s x)
    {p : V →L[ℝ] W} (hp : ∀ a : G, ∀ v : V, p (ρ a v) = τ a (p v))
    {v : X → V} (hv : (U.push ρ).SmoothSectionWithin 2 v s x) :
    (U.push τ).laplacianWithin g (Connection.push τ K) (fun x => p (v x)) s x =
      p ((U.push ρ).laplacianWithin g (Connection.push ρ K) v s x) := by
  have hU1 := hU.of_le (show (1 : ℕ∞) ≤ 2 by decide)
  exact Bundle.laplacianWithin_parallel hs hx (hU.push ρ) (hU1.push τ)
    (hK.push ρ hx hs hU1) (Bundle.smoothSectionWithin_intertwiner (fun y => hp (U.frame x y)))
    (EventuallyEq.of_eq (U.covariantDerivativeWithin_equiv K ρ τ s p hp)) hv

/-! ## Gauge covariance -/

variable {U' : Bundle X G} {u : X → G} {K : Connection X G}

omit [FiniteDimensional ℝ E] in
@[aos A] theorem Bundle.covariantDerivativeWithin_gaugeWithin_push_zero
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hU : U.RegularWithin 1 s x) (hU' : U'.RegularWithin 1 s x)
    (hu : U.SmoothBundleMapWithin U' 1 u s x) :
    ((U.push ρ).hom (U'.push ρ)).covariantDerivativeWithin
      (VectorConnection.hom (Connection.push ρ K) (Connection.push ρ (U.gaugeWithin U' u K s)))
      (fun x => (ρ (u x)).toContinuousLinearMap) s x = 0 := by
  refine (Bundle.covariantDerivativeWithin_congr hx ?_ .rfl).trans
    (Bundle.covariantDerivativeWithin_gaugeWithin_eq_zero (A := Connection.push ρ K) (u := ρ ∘ u) hx hs
      (hU.push ρ).self (hU'.push ρ).self (hu.push ρ))
  simp only [VectorConnection.hom, Bundle.gaugeWithin_push ρ hx hs hu]

@[aos A] theorem Bundle.covariantDivergenceWithin_gaugeWithin
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hU : U.RegularWithin 1 s x) (hU' : U'.RegularWithin 1 s x)
    (hu : U.SmoothBundleMapWithin U' 1 u s x)
    {α : X → E →L[ℝ] V} (hα : ((tangentBundle X).hom (U.push ρ)).SmoothSectionWithin 1 α s x) :
    (U'.push ρ).covariantDivergenceWithin g (Connection.push ρ (U.gaugeWithin U' u K s))
      (fun x => (ρ (u x)).toContinuousLinearMap ∘L α x) s x =
      ρ (u x) ((U.push ρ).covariantDivergenceWithin g (Connection.push ρ K) α s x) :=
  Bundle.covariantDivergenceWithin_parallel hs hx (hU.push ρ) (hU'.push ρ) (hu.push ρ).smoothSectionWithin
    (Bundle.covariantDerivativeWithin_gaugeWithin_push_zero hs hx hU hU' hu) hα

@[aos A] theorem Bundle.laplacianWithin_gaugeWithin
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hU : U.RegularWithin 2 s x) (hU' : U'.RegularWithin 1 s x)
    (hK : U.SmoothConnectionWithin 1 K s x) (hu : U.SmoothBundleMapWithin U' 1 u s x)
    {v : X → V} (hv : (U.push ρ).SmoothSectionWithin 2 v s x) :
    (U'.push ρ).laplacianWithin g (Connection.push ρ (U.gaugeWithin U' u K s))
      (fun x => ρ (u x) (v x)) s x =
      ρ (u x) ((U.push ρ).laplacianWithin g (Connection.push ρ K) v s x) := by
  have hU1 := hU.of_le (show (1 : ℕ∞) ≤ 2 by decide)
  refine Bundle.laplacianWithin_parallel hs hx (hU.push ρ) (hU'.push ρ)
    (hK.push ρ hx hs hU1) (hu.push ρ).smoothSectionWithin ?_ hv
  filter_upwards [eventually_mem_nhdsWithin, hU1.eventually, hU'.eventually,
    hu.eventually hU1 hU'] with y hy hUy hU'y huy
  exact Bundle.covariantDerivativeWithin_gaugeWithin_push_zero hs hy hUy hU'y huy

end Bundle

end Yamabe.Manifolds

end

end

end OAI
