module

public import OAI.Yamabe.MetricCollapse.CometricFamily
public import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Smooth.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
Coordinate changes affine along a vertical subspace and their inverses.
-/

namespace OAI

public section

namespace Yamabe.MetricCollapse

open Manifolds Filter Topology
open scoped Yamabe.NormedInstances

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Submodule ℝ E} {W : Submodule ℝ F} {x : E}

namespace ConstantAlong

variable {α β : Type} {f : E → α}

lemma const {c : α} : ConstantAlong V (fun _ => c) x :=
  Eventually.of_forall fun _ _ => rfl

lemma bot : ConstantAlong ⊥ f x :=
  Eventually.of_forall fun _ h => congrArg _ (sub_eq_zero.mp h)

lemma mono {V' : Submodule ℝ E} (hf : ConstantAlong V f x) (h : V' ≤ V) :
    ConstantAlong V' f x :=
  Eventually.mono hf fun _ h' m => h' (h m)

lemma eventually (hf : ConstantAlong V f x) : ∀ᶠ y in 𝓝 x, ConstantAlong V f y :=
  (tendsto_id.prodMk_nhds tendsto_id).eventually (eventually_eventually_nhds.mpr hf)

lemma congr {f' : E → α} (hf : ConstantAlong V f x) (he : f' =ᶠ[𝓝 x] f) :
    ConstantAlong V f' x := by
  filter_upwards [hf, continuousAt_fst.eventually he, continuousAt_snd.eventually he]
    with p hp h1 h2 m
  exact h2.trans ((hp m).trans h1.symm)

lemma postcomp (hf : ConstantAlong V f x) (g : α → β) :
    ConstantAlong V (g ∘ f) x :=
  Eventually.mono hf fun _ h m => congrArg g (h m)

lemma pair {g : E → β} (hf : ConstantAlong V f x) (hg : ConstantAlong V g x) :
    ConstantAlong V (fun y => (f y, g y)) x :=
  (Eventually.and hf hg).mono fun _ h m => Prod.ext (h.1 m) (h.2 m)

lemma op {γ : Type} {g : E → β} (hf : ConstantAlong V f x) (hg : ConstantAlong V g x)
    (op : α → β → γ) :
    ConstantAlong V (fun y => op (f y) (g y)) x :=
  (hf.pair hg).postcomp (Function.uncurry op)

lemma comp' {g : E → F} {k : F → α} (hk : ConstantAlong W k (g x)) (hc : ContinuousAt g x)
    (hg : ∀ᶠ p : E × E in 𝓝 (x, x), p.2 - p.1 ∈ V → g p.2 - g p.1 ∈ W) :
    ConstantAlong V (k ∘ g) x :=
  ((hc.prodMap_nhds hc).eventually hk |>.and hg).mono fun _ h m => h.1 (h.2 m)

lemma fst {z : E × F} (hf : ConstantAlong V f z.1) :
    ConstantAlong (V.prod W) (f ∘ Prod.fst) z :=
  hf.comp' continuousAt_fst (Eventually.of_forall fun _ h => h.1)

lemma snd {z : F × E} (hf : ConstantAlong V f z.2) :
    ConstantAlong (W.prod V) (f ∘ Prod.snd) z :=
  hf.comp' continuousAt_snd (Eventually.of_forall fun _ h => h.2)

lemma iff_affineAlong : ConstantAlong V f x ↔
    ∀ᶠ p : E × E in 𝓝 (x, 0), p.2 ∈ V → f (p.1 + p.2) = f p.1 := by
  constructor
  · intro h
    have t : Tendsto (fun p => (p.1, p.1 + p.2)) (𝓝 (x, 0)) (𝓝 (x, x)) :=
      (continuousAt_fst.prodMk_nhds <| (continuousAt_fst.add continuousAt_snd).tendsto).trans_eq
        (by simp)
    simpa using t.eventually h
  · intro h
    have t : Tendsto (fun p => (p.1, p.2 - p.1)) (𝓝 (x, x)) (𝓝 (x, 0)) := by
      nth_rw 1 [← sub_self x]
      exact continuousAt_fst.prodMk_nhds (continuousAt_snd.sub continuousAt_fst)
    simpa [ConstantAlong] using t.eventually h

end ConstantAlong

variable {f : E → F}

/-- The increment formula in vertical directions, locally. -/
@[expose] def AffineAlong (V : Submodule ℝ E) (W : Submodule ℝ F) (f : E → F) (x : E)
    (g : E → F) : Prop :=
  ∀ᶠ z : E × E in 𝓝 (x, 0), z.2 ∈ V →
    f (z.1 + z.2) = f z.1 + g z.2 ∧ g z.2 ∈ W

namespace AffineAlong

variable {g : E → F}

lemma eventually (hg : AffineAlong V W f x g) :
    ∀ᶠ y in 𝓝 x, AffineAlong V W f y g :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (eventually_eventually_nhds.mpr hg)

lemma center (hg : AffineAlong V W f x g) :
    ∀ᶠ v in 𝓝 0, v ∈ V → f (x + v) = f x + g v ∧ g v ∈ W :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hg

lemma constantAlong_diff (hg : AffineAlong V W f x g) :
    ConstantAlong V (diff f) x := by
  rw [ConstantAlong.iff_affineAlong]
  filter_upwards [eventually_eventually_nhds.mpr hg] with z hz m
  have e : (fun y => f (y + z.2)) =ᶠ[𝓝 z.1] fun y => f y + g z.2 :=
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hz).mono fun _ h => (h m).1
  rw [diff_selfModel, diff_selfModel, ← fderiv_comp_add_right,
    e.fderiv_eq, fderiv_add_const]

/-- Rigidity: on verticals, the relabeling g agrees with the differential.
Indeed Df is locally constant along verticals. -/
lemma rigid (hg : AffineAlong V W f x g) (hf : LocalDiffeomorphismAt ⊤ f x) :
    ∀ᶠ v in 𝓝 0, v ∈ V → g v = diff f x v := by
  let L := diff f x ∘L V.subtypeL
  have t : Tendsto (fun v : V => x + (v : E)) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (continuous_subtype_val.tendsto (0 : V))
  have d : ∀ᶠ v : V in 𝓝 0, HasFDerivAt (fun v : V => f (x + (v : E))) L v := by
    filter_upwards [t.eventually hf.eventually,
      (tendsto_const_nhds.prodMk_nhds t).eventually hg.constantAlong_diff] with v hv he
    have h : HasFDerivAt f (diff f x) (x + (v : E)) := by
      rw [← he (by simp), diff_selfModel]
      exact (hv.smoothAt.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    exact h.comp v (V.subtypeL.hasFDerivAt.const_add x)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp d
  have eq : Set.EqOn (fun v : V => f (x + (v : E))) (fun v => f x + L v) (Metric.ball 0 r) :=
    Metric.isOpen_ball.eqOn_of_fderiv_eq (𝕜 := ℝ) (convex_ball _ _).isPreconnected
      (fun _ hv => (h hv).differentiableAt.differentiableWithinAt)
      ((L.differentiable.const_add _).differentiableOn)
      (fun _ hv => (h hv).fderiv.trans (L.hasFDerivAt.const_add _).fderiv.symm)
      (Metric.mem_ball_self hr) (by simp)
  filter_upwards [hg.center, Metric.ball_mem_nhds _ hr] with v hv hr m
  exact add_left_cancel ((hv m).1.symm.trans (eq (x := ⟨v, m⟩) hr))

lemma canonical (hg : AffineAlong V W f x g) (hf : LocalDiffeomorphismAt ⊤ f x) :
    AffineAlong V W f x (diff f x) := by
  filter_upwards [hg, continuousAt_snd.eventually (hg.rigid hf)] with p hp he m
  rw [← he m]
  exact hp m

private lemma scale {P : E → Prop} (h : ∀ᶠ v in 𝓝 0, P v) (v : E) :
    ∃ a : ℝ, a ≠ 0 ∧ P (a • v) := by
  have t : Tendsto (fun a : ℝ => a • v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.tendsto (0 : ℝ)).smul (tendsto_const_nhds (x := v))
  exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)).and
    ((t.eventually h).filter_mono nhdsWithin_le_nhds)).exists

lemma maps (hg : AffineAlong V W f x g) (hf : LocalDiffeomorphismAt ⊤ f x) {v : E} (hv : v ∈ V) :
    diff f x v ∈ W := by
  obtain ⟨a, ha, h⟩ := scale (hg.canonical hf |>.center) v
  simpa [W.smul_mem_iff ha] using (h (V.smul_mem a hv)).2

lemma stable (hg : AffineAlong V W f x g) (hf : LocalDiffeomorphismAt ⊤ f x) :
    ∀ᶠ y in 𝓝 x, ∀ v ∈ V, diff f y v = diff f x v := by
  filter_upwards [(hg.canonical hf).eventually, hf.eventually] with y hy hf' v hv
  obtain ⟨a, ha, h⟩ := scale (hy.rigid hf') v
  apply smul_right_injective F ha
  simpa using (h (V.smul_mem a hv)).symm

end AffineAlong

namespace VerticalChange

lemma diff_invertible (hf : VerticalChange V W f x) : (diff f x).IsInvertible :=
  ⟨(hf.localDiffeomorphismAt.of_le le_top).diffEquiv, rfl⟩

lemma diff_mem (hf : VerticalChange V W f x) {v : E} (hv : v ∈ V) : diff f x v ∈ W :=
  Set.ext_iff.mp hf.image _ |>.mp ⟨v, hv, rfl⟩

lemma inverse_mem (hf : VerticalChange V W f x) {w : F} (hw : w ∈ W) :
    (diff f x).inverse w ∈ V := by
  obtain ⟨v, hv, rfl⟩ := Set.ext_iff.mp hf.image w |>.mpr hw
  rwa [hf.diff_invertible.inverse_apply_self]

lemma affineAlong (hf : VerticalChange V W f x) : AffineAlong V W f x (diff f x) := by
  filter_upwards [ConstantAlong.iff_affineAlong.mp hf.constantAlong_remainder] with p hp m
  refine ⟨?_, hf.diff_mem m⟩
  rw [← sub_eq_iff_eq_add', sub_eq_sub_iff_sub_eq_sub.mp (hp m)]
  simp

private lemma mk_affineAlong (hla : LocalDiffeomorphismAt ⊤ f x) (h : AffineAlong V W f x (diff f x))
    (hi : (diff f x) '' (V : Set E) = W) : VerticalChange V W f x := by
  refine ⟨hla, ConstantAlong.iff_affineAlong.mpr ?_, hi⟩
  filter_upwards [h] with p hp m
  simp [(hp m).1]

/-- To check verticality (in finite dimensions): it suffices to exhibit a relabeling
`g` for the vertical translations. No linearity or surjectivity assumption on `g` is
needed. -/
lemma of_increment [FiniteDimensional ℝ F] (hf : LocalDiffeomorphismAt ⊤ f x)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W) (g : E → F)
    (hg : AffineAlong V W f x g) :
    VerticalChange V W f x := by
  refine mk_affineAlong hf (hg.canonical hf) ?_
  let e := (hf.of_le le_top).diffEquiv.toLinearEquiv
  have h : V.map e.toLinearMap ≤ W := by
    rintro _ ⟨v, hv, rfl⟩
    exact hg.maps hf hv
  exact congrArg (fun A : Submodule ℝ F => (A : Set F))
    (Submodule.eq_of_le_of_finrank_eq h ((e.finrank_map_eq V).trans hdim))

lemma of_linear (hf : LocalDiffeomorphismAt ⊤ f x) (L : E →L[ℝ] F)
    (hi : L '' (V : Set E) = W)
    (hg : ∀ᶠ z : E × E in 𝓝 (x, 0), z.2 ∈ V → f (z.1 + z.2) = f z.1 + L z.2) :
    VerticalChange V W f x := by
  have h : AffineAlong V W f x L :=
    hg.mono fun _ e m => ⟨e m, (Set.ext_iff.mp hi _).mp ⟨_, m, rfl⟩⟩
  refine mk_affineAlong hf (h.canonical hf) ((Set.EqOn.image_eq ?_).trans hi)
  intro v hv
  obtain ⟨a, ha, he⟩ := AffineAlong.scale (h.rigid hf) v
  apply smul_right_injective F ha
  simpa using (he (V.smul_mem a hv)).symm

lemma constantAlong_diff (hf : VerticalChange V W f x) : ConstantAlong V (diff f) x :=
    hf.affineAlong.constantAlong_diff

lemma stable_inverse (hf : VerticalChange V W f x) :
    ∀ᶠ y in 𝓝 x, ∀ w ∈ W, (diff f y).inverse w = (diff f x).inverse w := by
  filter_upwards [hf.affineAlong.stable hf.localDiffeomorphismAt, hf.localDiffeomorphismAt.eventually] with y hs hy w hw
  have i : (diff f y).IsInvertible := ⟨(hy.of_le le_top).diffEquiv, rfl⟩
  apply i.injective
  rw [i.self_apply_inverse, hs _ (hf.inverse_mem hw), hf.diff_invertible.self_apply_inverse]

lemma eventually (hf : VerticalChange V W f x) : ∀ᶠ y in 𝓝 x, VerticalChange V W f y := by
  filter_upwards [hf.affineAlong.eventually, hf.localDiffeomorphismAt.eventually] with y h l
  exact of_linear l _ hf.image (Eventually.mono h fun _ hp m => (hp m).1)

lemma bot (hf : LocalDiffeomorphismAt ⊤ f x) : VerticalChange ⊥ ⊥ f x :=
  ⟨hf, ConstantAlong.bot, by simp⟩

lemma congr {f' : E → F} (hf : VerticalChange V W f x) (he : f' =ᶠ[𝓝 x] f) :
    VerticalChange V W f' x := by
  refine ⟨hf.localDiffeomorphismAt.congr he, ?_, by rw [diff_congr he]; exact hf.image⟩
  rw [diff_congr he]
  exact hf.constantAlong_remainder.congr (he.sub .rfl)

lemma id : VerticalChange V V id x :=
  of_linear LocalDiffeomorphismAt.id (.id ℝ E) (Set.image_id _) (Eventually.of_forall fun _ _ => rfl)

lemma add_right (v : E) : VerticalChange V V (· + v) x := by
  refine of_linear ?_ (.id ℝ E) (Set.image_id _)
    (Eventually.of_forall fun _ _ => add_right_comm ..)
  exact ⟨(· - v), smoothAt_id.add smoothAt_const, smoothAt_id.sub smoothAt_const, by simp, by simp⟩

lemma symm {g : F → E} (hf : VerticalChange V W f x) (hg : LocalInverseAt ⊤ f g x) :
    VerticalChange W V g (f x) := by
  refine of_linear hg.symm.localDiffeomorphismAt (diff f x).inverse ?_ ?_
  · rw [← hf.image, Set.image_image]
    simp [hf.diff_invertible]
  have t : Tendsto (fun p => (g p.1, (diff f x).inverse p.2))
      (𝓝 (f x, 0)) (𝓝 (x, 0)) :=
    hg.inv_tendsto.prodMap_nhds <| by simpa using (diff f x).inverse.continuous.tendsto 0
  have a : Tendsto (fun q => q.1 + q.2) (𝓝 (x, 0)) (𝓝 x) :=
    (continuousAt_fst.add continuousAt_snd).tendsto.trans_eq (by simp)
  filter_upwards [t.eventually hf.affineAlong, continuousAt_fst.eventually hg.right,
    (a.comp t).eventually hg.left] with p hp h1 h2 m
  have e := (hp (hf.inverse_mem m)).1
  simpa [Function.comp_def, e, h1, hf.diff_invertible] using h2

variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {P : Submodule ℝ G} {Q : Submodule ℝ H}

lemma comp {g : F → G} (hg : VerticalChange W P g (f x)) (hf : VerticalChange V W f x) :
    VerticalChange V P (g ∘ f) x := by
  refine of_linear (hg.localDiffeomorphismAt.comp hf.localDiffeomorphismAt) (diff g (f x) ∘L diff f x) ?_ ?_
  · rw [← hg.image, ← hf.image, Set.image_image]
    rfl
  have t : Tendsto (fun p => (f p.1, diff f x p.2))
      (𝓝 (x, 0)) (𝓝 (f x, 0)) :=
    hf.localDiffeomorphismAt.continuousAt.prodMap_nhds (by simpa using (diff f x).continuous.tendsto 0)
  filter_upwards [hf.affineAlong, t.eventually hg.affineAlong] with p hp he m
  rw [Function.comp_apply, (hp m).1]
  exact (he (hp m).2).1

lemma prodMap {g : G → H} {y : G} (hf : VerticalChange V W f x) (hg : VerticalChange P Q g y) :
    VerticalChange (V.prod P) (W.prod Q) (Prod.map f g) (x, y) := by
  refine of_linear (hf.localDiffeomorphismAt.prodMap hg.localDiffeomorphismAt) ((diff f x).prodMap (diff g y)) ?_ ?_
  · exact (Set.prodMap_image_prod _ _ _ _).trans (congrArg₂ Set.prod hf.image hg.image)
  have t : Tendsto (fun p => (p.1.1, p.2.1)) (𝓝 ((x, y), (0 : E × G))) (𝓝 (x, 0)) :=
    continuousAt_fst.prodMap_nhds continuousAt_fst
  have u : Tendsto (fun p => (p.1.2, p.2.2)) (𝓝 ((x, y), (0 : E × G))) (𝓝 (y, 0)) :=
    continuousAt_snd.prodMap_nhds continuousAt_snd
  filter_upwards [t.eventually hf.affineAlong, u.eventually hg.affineAlong] with p hp hq m
  exact Prod.ext (hp m.1).1 (hq m.2).1

lemma maps (hf : VerticalChange V W f x) :
    ∀ᶠ z : E × E in 𝓝 (x, x), z.2 - z.1 ∈ V → f z.2 - f z.1 ∈ W := by
  filter_upwards [hf.constantAlong_remainder] with p hp m
  rw [sub_eq_sub_iff_sub_eq_sub.mp (hp m), ← map_sub]
  exact hf.diff_mem m

end VerticalChange

lemma ConstantAlong.comp {α : Type} {g : F → α} (hg : ConstantAlong W g (f x))
    (hf : VerticalChange V W f x) :
    ConstantAlong V (g ∘ f) x :=
  hg.comp' hf.localDiffeomorphismAt.continuousAt hf.maps

end Yamabe.MetricCollapse

end

end OAI
