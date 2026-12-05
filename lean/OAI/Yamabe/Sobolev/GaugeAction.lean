module

public import OAI.Yamabe.Manifolds.Bundle.MixedMaps
public import OAI.Yamabe.Manifolds.Bundle.MixedConnections
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Sobolev.MixedBasic
import OAI.Yamabe.Sobolev.MixedComposition
import OAI.Yamabe.Sobolev.MixedDerivatives
import OAI.Yamabe.Manifolds.Bundle.SobolevMaps
import OAI.Yamabe.Manifolds.Bundle.SmoothConnections
import OAI.Yamabe.Manifolds.Lie.Tangent

namespace OAI

/-!
# Mixed regularity and gauge action

* For a family of Lie group-valued functions of mixed regularity,
  taking the left logarithmic derivative costs one spatial order.
  Use exponential coordinates to reduce to cost of differentiation of
  a vector-valued mixed family.
* For a bundle isomorphism of mixed regularity acting on a connection
  of mixed regularity (one spatial order less), the transformed connection
  retains its regularity. In local frames apply the preceding result
  as well as postcomposition with the adjoint representation.
  To use the local-frame calculation we also use the embedding from
  mixed regularity into once spatially differentiable.
-/

public section

namespace Yamabe
open Manifolds Sobolev

sobModels X E
variable
  {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [FiniteDimensional ℝ (Lie G)]
  {Z : Type} [TopologicalSpace Z] [Space Z]
  {s : Set Z} {z : Z} {x : X}
  {n : ℕ∞} {m : ℕ} [HighOrder m]
  {u : Z → X → G}

open Set Filter Topology
open scoped LieCharts

theorem Sobolev.MixedRegularityWithin.leftD (hu : MixedRegularityWithin n (m+1) u s z x) :
    ((tangentBundle X).hom 1).MixedSectionWithin n m (fun w => Lie.logDerivative (u w)) s z x := by
  -- Write u locally as f ∘ v, where v is Lie-algebra-valued. Differentiate
  -- v in mixed Sobolev spaces and use leftD u = (leftD f) ∘L dv.
  let a := u z x
  let v (w) (y) := Lie.log G (a⁻¹ * u w y)
  let f t := a * Lie.exp G t
  have hd : MixedRegularityWithin n (m+1) (fun w y => a⁻¹ * u w y) s z x :=
    hu.post (g := fun g => a⁻¹ * g) (smoothAt_const.gmul smoothAt_id)
  have hv : MixedRegularityWithin n (m+1) v s z x :=
    hd.post (g := Lie.log G) (by simpa [a] using (Lie.smoothAt_log G).of_le le_top)
  have hf : Smooth ⊤ f := smooth_const.gmul (Lie.smooth_exp G)
  have hDf : Smooth ⊤ (Lie.logDerivative f) := by
    have h := Smooth.logDerivative (n := ⊤) (hf.of_le le_top)
    rw [tangentBundle_self, Bundle.hom_one_one] at h
    exact h
  have hm := (hv.post ((hDf.of_le le_top).smoothAt)).lower (Nat.le_add_right m 1)
  have hm' := hm.clm_comp hv.dx_fr

  have he : ∀ᶠ p in 𝓝[insert z s ×ˢ univ] (z, x),
      u p.1 p.2 = f (v p.1 p.2) := by
    have ht := hd.insert_self.continuousWithinAt.tendsto
    simp only [a, inv_mul_cancel] at ht
    filter_upwards [ht.eventually (Lie.exp_log_ee G)] with p hp
    exact (congrArg (a * ·) hp).trans (mul_inv_cancel_left a _) |>.symm

  change MixedRegularityWithin n m (fun w y => diff (u w) y ∘L ((tangentBundle X).frame x y).toContinuousLinearMap) s z x
  apply hm'.congr
  filter_upwards [hv.eventually, eventually_eventually_nhdsWithin.mpr he,
    self_mem_nhdsWithin] with p hvp hep hp
  have h1 : SmoothAt 1 (v p.1) p.2 := by
    simpa using hvp.right (r := 1) (by have := high_order m; omega)
  have ht : Tendsto (fun y => (p.1, y)) (𝓝 p.2)
      (𝓝[insert z s ×ˢ univ] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_const.prodMk_nhds tendsto_id,
      Eventually.of_forall (fun _ => ⟨hp.1, trivial⟩)⟩
  have ee : u p.1 =ᶠ[𝓝 p.2] f ∘ v p.1 := ht.eventually hep
  rw [diff_congr ee, diff_comp (hf.of_le le_top).smoothAt h1]
  rfl

theorem Manifolds.Bundle.MixedConnectionWithin.gauge {P Q : Bundle X G} {A : Z → Connection X G}
    (h : P.MixedConnectionWithin n m A s z x) (hP : P.RegularAt ⊤ x) (hQ : Q.RegularAt ⊤ x)
    (hu : P.MixedMapWithin Q n (m+1) u s z x) :
    Q.MixedConnectionWithin n m (fun w => P.gauge Q (u w) (A w)) s z x := by
  let g w y := (Q.frame x y)⁻¹ * u w y * P.frame x y
  have hg : MixedRegularityWithin n (m+1) g s z x := hu.frame
  have hb := (hg.lower (Nat.le_add_right m 1)).post
    (g := fun a => (Lie.Ad G a).toContinuousLinearMap)
    (((Lie.Ad G).smooth.of_le le_top).smoothAt.cle_coe)
  have hi := hg.post (g := fun a => a⁻¹) smoothAt_id.ginv
  have hd : MixedRegularityWithin n m
      (fun w y => Lie.logDerivative (g w)⁻¹ y ∘L ((tangentBundle X).frame x y).toContinuousLinearMap) s z x :=
    hi.leftD
  change MixedRegularityWithin n m (fun w => P.connectionCoefficient x (A w) univ) s z x at h
  have hm' := hb.clm_comp h
  have hm := (hm'.prodMk hd).post (g := fun p => p.1 + p.2)
    (smoothAt_fst.add smoothAt_snd)
  apply hm.congr
  have ht : Tendsto Prod.snd (𝓝[insert z s ×ˢ univ] (z, x)) (𝓝 x) :=
    continuous_snd.continuousWithinAt
  have hp : P.RegularAt 1 x := hP.of_le le_top
  have hq : Q.RegularAt 1 x := hQ.of_le le_top
  filter_upwards [ht.eventually hp.eventually, ht.eventually hq.eventually,
    ht.eventually hp.eventually_frame, ht.eventually hq.eventually_frame,
    hu.eventually hP hQ] with p hp hq hpf hqf hup
  have h1 : P.SmoothBundleMapAt Q 1 (u p.1) p.2 := by
    simpa using hup.right 1 (by have := high_order m; omega)
  exact Bundle.connectionCoefficient_gaugeWithin (mem_univ _) uniqueDiffOnLeaves_univ hp hq hpf hqf h1 _

end Yamabe

end
end OAI

namespace OAI

public section

namespace Yamabe
open Manifolds Sobolev

sobModels X E
variable
  {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [FiniteDimensional ℝ (Lie G)]
  {Z : Type} [TopologicalSpace Z] [Space Z]
  {s : Set Z} {z : Z} {x : X}
  {n : ℕ∞} {m : ℕ} [HighOrder m]
  {u : Z → X → G}

end Yamabe

end

end OAI
