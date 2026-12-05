module
public import OAI.Yamabe.Manifolds.Bundle.Basic
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Monopole.ConfigurationPullbackLinear
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.LocalAgreement
import OAI.Yamabe.Manifolds.BundleTangentRegularity

namespace OAI

/-!
# Configuration transport

Functoriality of pullback and gauge actions.
The Within laws are stated at point germs; in particular use univ to work on open sets.
Common global variants also below.
-/

public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe
open Monopole Manifolds Filter Set Topology

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type} [TopologicalSpace Y] [Space Y]
  {F : Type} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Z : Type} [TopologicalSpace Z] [Space Z]
  {H : Type} [Model Z H] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [RegularModel X ⊤] [RegularModel Y ⊤] [RegularModel Z ⊤]
variable {s : Set X} {f : X → Y} {t : Set Y} {x : X}

variable {n : ℕ∞}

namespace Monopole.Configuration

theorem pullW_id (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (z : Configuration X) :
    pullW id z s x = z x :=
  Prod.ext (Connection.pullWithin_id hx hs z.A) rfl

theorem pullW_comp {g : Y → Z} (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hg : SmoothWithin 1 g t (f x)) (hf : SmoothWithin 1 f s x) (hm : MapsTo f s t)
    (z : Configuration Z) :
    pullW (g ∘ f) z s x = pullW f (pullW g z t) s x :=
  Prod.ext (Connection.pullWithin_comp hx hs ht hg hf hm z.A) rfl

omit [RegularModel Y ⊤] in
theorem pullW_congr {g : X → Y} {z w : Configuration Y}
    (hx : x ∈ s) (hf : f =ᶠ[𝓝[s] x] g) (hz : z (f x) = w (f x)) :
    pullW f z s x = pullW g w s x := by
  have h : f x = g x := hf.self_of_nhdsWithin hx
  rw [pullW_eq _ _ hz]
  rw [pullW_apply, pullW_apply, h, diffWithin_congr hx hf]

theorem pullW_mono {r : Set X} (hx : x ∈ r) (hr : UniqueDiffOnLeaves r) (_hs : UniqueDiffOnLeaves s)
    (hrs : s ∈ 𝓝[r] x) (hf : SmoothWithin 1 f s x) (z : Configuration Y) :
    pullW f z r x = pullW f z s x := by
  rw [pullW_apply, pullW_apply, diffWithin_mono_uniqueDiffWithinLeaf (hr x hx) hf hrs]

omit [RegularModel Y ⊤] in
theorem pullW_of_mem (hs : s ∈ 𝓝 x) (z : Configuration Y) :
    pullW f z s x = pull f z x := by
  rw [pullW_apply, pull, pullW_apply, diffWithin_of_mem f hs]

theorem pull_id (z : Configuration X) : pull id z = z :=
  funext fun _ => pullW_id (mem_univ _) uniqueDiffOnLeaves_univ z

theorem pull_comp {g : Y → Z} (hg : Smooth 1 g) (hf : Smooth 1 f) (z : Configuration Z) :
    pull (g ∘ f) z = pull f (pull g z) :=
  funext fun _ => pullW_comp (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (hg _) (hf _) (mapsTo_univ _ _) z

end Monopole.Configuration

namespace Manifolds.Bundle

section Pull
variable {B C : Bundle Y SpinGaugeGroup} {z : Configuration Y} {k : Y → SpinGaugeGroup}

theorem SmoothConfigWithin.pullWithin (hz : B.SmoothConfigWithin n z t (f x)) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hf : SmoothWithin (n+1) f s x) (hm : MapsTo f s t) (hB : B.RegularWithin 1 t (f x)) :
    (B.pull f).SmoothConfigWithin n (z.pullW f s) s x :=
  ⟨hz.A.pullWithin hx hs ht hf hm (hB.push SpinGaugeGroup.adj), hz.v.pull (hf.of_le le_self_add) hm⟩

theorem SmoothSectionWithin.configDifferences_pullWithin
    (hz : B.configDifferences.SmoothSectionWithin n z t (f x)) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin (n+1) f s x) (hm : MapsTo f s t) :
    (B.pull f).configDifferences.SmoothSectionWithin n (z.pullW f s) s x := by
  change ((((tangentBundle Y).hom B.gaugeAlgebraBundle).sum B.positiveSpinors).SmoothSectionWithin _ z _ _) at hz
  have h := hf.of_le (show n ≤ n+1 from le_self_add)
  have h1 : (((tangentBundle Y).pull f).hom (B.pull f).gaugeAlgebraBundle).SmoothSectionWithin n (z.A ∘ f) s x :=
    hz.fst.pull h hm
  have h2 : (B.pull f).positiveSpinors.SmoothSectionWithin n (z.v ∘ f) s x := hz.snd.pull h hm
  have h3 := (h1.clm_comp (hf.smoothSectionWithin_diffWithin le_rfl hx hs)).prodMk h2
  exact h3

theorem pullWithin_actWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hf : SmoothWithin 1 f s x) (hm : MapsTo f s t) (hk : B.SmoothBundleMapWithin C 1 k t (f x)) (z : Configuration Y) :
    Configuration.pullW f (B.actWithin C k z t) s x =
      (B.pull f).actWithin (C.pull f) (k ∘ f) (z.pullW f s) s x :=
  Prod.ext (gaugeWithin_pullWithin hx hs ht hf hm (hk.push SpinGaugeGroup.adj) z.A).symm rfl

theorem SmoothConfigAt.pull (hz : B.SmoothConfigAt n z (f x)) (hf : SmoothAt (n+1) f x)
    (hB : B.RegularAt 1 (f x)) :
    (B.pull f).SmoothConfigAt n (z.pull f) x :=
  SmoothConfigWithin.pullWithin hz (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hf (mapsTo_univ _ _) hB

theorem SmoothConfigOn.pullWithin (hz : B.SmoothConfigOn n z t) (hs : UniqueDiffOnLeaves s)
    (ht : UniqueDiffOnLeaves t)
    (hf : SmoothOn (n+1) f s) (hm : MapsTo f s t) (hB : B.RegularOn 1 t) :
    (B.pull f).SmoothConfigOn n (z.pullW f s) s :=
  fun _ hx => (hz _ (hm hx)).pullWithin hx hs ht (hf _ hx) hm (hB _ (hm hx))

theorem SmoothConfig.pull (hz : B.SmoothConfig n z) (hf : Smooth (n+1) f) (hB : B.Regular 1) :
    (B.pull f).SmoothConfig n (z.pull f) :=
  fun _ => (hz _).pull (hf _) (hB _)

theorem SmoothConfigOn.pull (hz : B.SmoothConfigOn n z t) (hs : IsOpen s) (ht : IsOpen t)
    (hf : SmoothOn (n+1) f s) (hm : MapsTo f s t) (hB : B.RegularOn 1 t) :
    (B.pull f).SmoothConfigOn n (z.pull f) s := by
  intro x hx
  have h := hz.pullWithin (uniqueDiffOnLeaves_of_isOpen hs) (uniqueDiffOnLeaves_of_isOpen ht) hf hm hB x hx
  exact h.congr hx (fun _ hy => (Configuration.pullW_of_mem (hs.mem_nhds hy) _).symm)

theorem pull_act (hf : Smooth 1 f) (hk : B.SmoothBundleMap C 1 k) (z : Configuration Y) :
    Configuration.pull f (B.act C k z) = (B.pull f).act (C.pull f) (k ∘ f) (z.pull f) :=
  funext fun _ => pullWithin_actWithin (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (hf _) (mapsTo_univ _ _) (hk _) z

end Pull

variable {B C D : Bundle X SpinGaugeGroup} {k l : X → SpinGaugeGroup} {z w : Configuration X}

theorem AgreesWithin.actWithin_congr {B' C' : Bundle X SpinGaugeGroup}
    (hB : B.AgreesWithin B' s x) (hC : C.AgreesWithin C' s x)
    (hk : k =ᶠ[𝓝[insert x s] x] l) (hz : z x = w x) :
    B.actWithin C k z s x = B'.actWithin C' l w s x := by
  rw [B.actWithin_eq _ _ _ hz]
  apply Prod.ext
  · exact (hB.push SpinGaugeGroup.adj).gaugeWithin_congr (hC.push SpinGaugeGroup.adj) (hk.fun_comp SpinGaugeGroup.adj) rfl
  · change SpinGaugeGroup.pos (k x) _ = SpinGaugeGroup.pos (l x) _
    rw [hk.self_of_nhdsWithin (mem_insert _ _)]

theorem actWithin_congr (hx : x ∈ s) (hk : k =ᶠ[𝓝[s] x] l) (hz : z x = w x) :
    B.actWithin C k z s x = B.actWithin C l w s x :=
  AgreesWithin.actWithin_congr .rfl .rfl (by rwa [insert_eq_of_mem hx]) hz

omit [RegularModel X ⊤] in
theorem actWithin_inj :
    B.actWithin C k z s x = B.actWithin C k w s x ↔ z x = w x := by
  refine ⟨fun h => Prod.ext ?_ ?_, B.actWithin_eq _ _ _⟩
  · exact gaugeWithin_inj.mp (congrArg Prod.fst h)
  · exact (SpinGaugeGroup.pos (k x)).injective (congrArg Prod.snd h)

theorem actWithin_mono {r : Set X} (hx : x ∈ r) (hr : UniqueDiffOnLeaves r)
    (hs : UniqueDiffOnLeaves s)
    (hrs : s ∈ 𝓝[r] x) (hk : B.SmoothBundleMapWithin C 1 k s x) (z : Configuration X) :
    B.actWithin C k z r x = B.actWithin C k z s x :=
  Prod.ext (gaugeWithin_mono_of_mem_nhdsWithin hx hr hs hrs (hk.push SpinGaugeGroup.adj)) rfl

theorem actWithin_of_mem (hs : s ∈ 𝓝 x) :
    B.actWithin C k z s x = B.act C k z x :=
  Prod.ext (gaugeWithin_of_mem_nhds hs) rfl

omit [RegularModel X ⊤] in
theorem actWithin_one (B : Bundle X SpinGaugeGroup) (z : Configuration X) (s : Set X) :
    B.actWithin B 1 z s = z := by
  apply Configuration.ext
  · rw [actWithin_A, show SpinGaugeGroup.adj ∘ (1 : X → SpinGaugeGroup) = 1 from funext fun _ => map_one _,
        gaugeWithin_one]
  · funext x
    change SpinGaugeGroup.pos 1 (z.v x) = _
    rw [map_one]; rfl

theorem actWithin_mul (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hB : B.RegularWithin 1 s x) (hC : C.RegularWithin 1 s x) (hD : D.RegularWithin 1 s x)
    (hk : B.SmoothBundleMapWithin C 1 k s x) (hl : C.SmoothBundleMapWithin D 1 l s x) (z : Configuration X) :
    B.actWithin D (l * k) z s x = C.actWithin D l (B.actWithin C k z s) s x := by
  apply Prod.ext
  · change B.adjointGaugeBundle.gaugeWithin D.adjointGaugeBundle (SpinGaugeGroup.adj ∘ (l*k)) _ _ _ = _
    rw [show SpinGaugeGroup.adj ∘ (l*k) = (SpinGaugeGroup.adj ∘ l) * (SpinGaugeGroup.adj ∘ k) from
      funext fun _ => map_mul _ _ _]
    exact (gaugeWithin_gaugeWithin hx hs (hB.push SpinGaugeGroup.adj) (hC.push SpinGaugeGroup.adj) (hD.push SpinGaugeGroup.adj)
      (hk.push SpinGaugeGroup.adj) (hl.push SpinGaugeGroup.adj) z.A).symm
  · change SpinGaugeGroup.pos ((l*k) x) _ = _
    rw [Pi.mul_apply, map_mul]; rfl

theorem actWithin_inv_actWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hB : B.RegularWithin 1 s x) (hC : C.RegularWithin 1 s x)
    (hk : B.SmoothBundleMapWithin C 1 k s x) (z : Configuration X) :
    C.actWithin B k⁻¹ (B.actWithin C k z s) s x = z x := by
  rw [← actWithin_mul hx hs hB hC hB hk (l := k⁻¹) hk.inv, inv_mul_cancel, actWithin_one]

omit [RegularModel X ⊤] in
theorem act_one (B : Bundle X SpinGaugeGroup) (z : Configuration X) : B.act B 1 z = z :=
    actWithin_one _ _ _

theorem act_mul (hB : B.Regular 1) (hC : C.Regular 1) (hD : D.Regular 1)
    (hk : B.SmoothBundleMap C 1 k) (hl : C.SmoothBundleMap D 1 l) (z : Configuration X) :
    B.act D (l * k) z = C.act D l (B.act C k z) :=
  funext fun _ => actWithin_mul (mem_univ _) uniqueDiffOnLeaves_univ (hB _) (hC _) (hD _) (hk _) (hl _) _

theorem act_inv_act (hB : B.Regular 1) (hC : C.Regular 1)
    (hk : B.SmoothBundleMap C 1 k) (z : Configuration X) :
    C.act B k⁻¹ (B.act C k z) = z :=
  funext fun _ => actWithin_inv_actWithin (mem_univ _) uniqueDiffOnLeaves_univ (hB _) (hC _) (hk _) _

theorem SmoothConfigWithin.actWithin (hz : B.SmoothConfigWithin n z s x) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s)
    (hB : B.RegularWithin (n+1) s x) (hC : C.RegularWithin (n+1) s x)
    (hk : B.SmoothBundleMapWithin C (n+1) k s x) :
    C.SmoothConfigWithin n (B.actWithin C k z s) s x :=
  ⟨hz.A.gaugeWithin hx hs (hB.push SpinGaugeGroup.adj) (hC.push SpinGaugeGroup.adj) (hk.push SpinGaugeGroup.adj),
   ((hk.of_le le_self_add).push SpinGaugeGroup.pos).cle_apply hz.v⟩

theorem SmoothConfigAt.act (hz : B.SmoothConfigAt n z x)
    (hB : B.RegularAt (n+1) x) (hC : C.RegularAt (n+1) x)
    (hk : B.SmoothBundleMapAt C (n+1) k x) :
    C.SmoothConfigAt n (B.act C k z) x :=
  SmoothConfigWithin.actWithin hz (mem_univ _) uniqueDiffOnLeaves_univ hB hC hk

theorem SmoothConfigOn.actWithin (hz : B.SmoothConfigOn n z s) (hs : UniqueDiffOnLeaves s)
    (hB : B.RegularOn (n+1) s) (hC : C.RegularOn (n+1) s)
    (hk : B.SmoothBundleMapOn C (n+1) k s) :
    C.SmoothConfigOn n (B.actWithin C k z s) s :=
  fun _ hx => (hz _ hx).actWithin hx hs (hB _ hx) (hC _ hx) (hk _ hx)

theorem SmoothConfigOn.act (hz : B.SmoothConfigOn n z s) (hs : IsOpen s)
    (hB : B.RegularOn (n+1) s) (hC : C.RegularOn (n+1) s)
    (hk : B.SmoothBundleMapOn C (n+1) k s) :
    C.SmoothConfigOn n (B.act C k z) s := by
  intro x hx
  have h := hz.actWithin (uniqueDiffOnLeaves_of_isOpen hs) hB hC hk x hx
  exact h.congr hx (fun _ hy => (actWithin_of_mem (hs.mem_nhds hy)).symm)

theorem SmoothConfig.act (hz : B.SmoothConfig n z)
    (hB : B.Regular (n+1)) (hC : C.Regular (n+1))
    (hk : B.SmoothBundleMap C (n+1) k) :
    C.SmoothConfig n (B.act C k z) :=
  fun _ => (hz _).act (hB _) (hC _) (hk _)

omit [RegularModel X ⊤] in
theorem SmoothBundleMapWithin.cfgAct (hk : B.SmoothBundleMapWithin C n k s x) :
    B.configDifferences.SmoothBundleMapWithin C.configDifferences n (SpinGaugeGroup.cfgAct X ∘ k) s x :=
  ((smoothBundleMapWithin_one (P := tangentBundle X)).arrowCongr (hk.push SpinGaugeGroup.adGauge)).prodCongr (hk.push SpinGaugeGroup.pos)

omit [RegularModel X ⊤] in
theorem SmoothSectionWithin.linAct (hz : B.configDifferences.SmoothSectionWithin n z s x)
    (hk : B.SmoothBundleMapWithin C n k s x) :
    C.configDifferences.SmoothSectionWithin n (Configuration.linAct k z) s x :=
  hk.cfgAct.cle_apply hz

theorem SmoothSectionWithin.equationTarget_act {v : Output X}
    (hv : B.equationTarget.SmoothSectionWithin n v s x) (hk : B.SmoothBundleMapWithin C n k s x) :
    C.equationTarget.SmoothSectionWithin n (Output.act k v) s x :=
  (hk.push SpinGaugeGroup.out).cle_apply hv

end Manifolds.Bundle
end Yamabe

end

end OAI
