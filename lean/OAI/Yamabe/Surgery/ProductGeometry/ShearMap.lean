module

public import OAI.Yamabe.Surgery.ProductGeometry.ShearForm
public import OAI.Yamabe.Manifolds.ProductModel
public import OAI.Yamabe.Manifolds.TorusBasic
public import OAI.Yamabe.Surgery.ProductGeometry.ShearEuclid
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace OAI

/-!
# Hamiltonian flows and seam shears

Proves `geometry`, the API needed for constructing manifold transition
maps. Also contains conservation laws used to build metrics.

## Calculus shorthands
-/

public section
namespace Yamabe.Surgery.ProductGeometry.Shear

open Manifolds Filter Topology

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X ⊤]
variable {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel Y ⊤]
variable {Z G : Type*} [TopologicalSpace Z] [Space Z] [Model Z G]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [RegularModel Z ⊤]

variable {f : X → Y} {x : X}

lemma df_chain₁ {g : Y → Z} (hg : SmoothAt 1 g (f x)) (hf : SmoothAt 1 f x) (v : E) :
    diff (g ∘ f) x v = diff g (f x) (diff f x v) := by rw [diff_comp hg hf]; rfl

lemma df_chain {g : Y → Z} (hg : SmoothAt ⊤ g (f x)) (hf : SmoothAt ⊤ f x) (v : E) :
    diff (g ∘ f) x v = diff g (f x) (diff f x v) :=
  df_chain₁ (hg.of_le le_top) (hf.of_le le_top) v

lemma df_id (x : X) (v : E) : diff id x v = v := by rw [diff_id]; rfl

lemma df_over (hf : SmoothAt ⊤ f x) (z : Z) (v : G × E) :
    diff (fun p : Z × X => (p.1, f p.2)) (z,x) v = (v.1, diff f x v.2) := by
  have hd : SmoothAt 1 f (z,x).2 := hf.of_le le_top
  change diff (fun p : Z × X => (p.1, (f ∘ Prod.snd) p)) _ _ = _
  rw [diff_prodMk smoothAt_fst (hd.comp smoothAt_snd), diff_comp hd smoothAt_snd, diff_prod1, diff_prod2]
  rfl

lemma df_coord_angle (c : UnitAddCircle) :
    ∀ᶠ u in 𝓝 c, ∀ v, diff (coord c) u v = v := by
  filter_upwards [eventually_diff_coord_circle c] with _ hu v
  rw [hu]; rfl

lemma neg_angle : Smooth ⊤ (fun c : UnitAddCircle => -c) :=
  smooth_id.neg_circle

lemma add_angle : Smooth ⊤ (fun p : UnitAddCircle × UnitAddCircle => p.1+p.2) :=
  smooth_fst.add_circle smooth_snd

private lemma df_aff_angle (d : ℤ) (c z : UnitAddCircle) (v : ℝ) :
    diff (fun y => d • y + c) z v = d * v := by
  let f : UnitAddCircle → UnitAddCircle := fun y => d • y + c
  let g : ℝ → ℝ := fun y => d * y + circleLog c
  let e : ℝ → UnitAddCircle := (↑)
  have sf : Smooth ⊤ f := (smooth_id.zsmul_circle d).add_circle smooth_const
  have sg : Smooth ⊤ g := Smooth.of_contDiff (by unfold g; fun_prop)
  have se : Smooth ⊤ e := smooth_coe_circle
  have he : f ∘ e = e ∘ g := by
    ext y
    simp [f, g, e, ← zsmul_eq_mul]
  have hd := df_chain (sf (e (circleLog z))) (se (circleLog z)) v
  rw [he, df_chain (se _) (sg _), diff_coe_circle, diff_coe_circle, diff_selfModel] at hd
  rw [mul_comm]
  simpa [e, g] using hd.symm

lemma df_neg_angle (c : UnitAddCircle) (v : ℝ) :
    diff (fun z => -z) c v = -v := by
  simpa using df_aff_angle (-1) 0 c v

lemma df_cuff_angle (d : ℤ) (c : UnitAddCircle) (z : Cyl) (v : ℝ × ℝ) :
    diff (fun y : Cyl => d • y.2 + c) z v = d * v.2 := by
  have hs : Smooth ⊤ (fun y => d • y + c) := (smooth_id.zsmul_circle d).add_circle smooth_const
  refine (df_chain (hs z.2) smoothAt_snd v).trans ?_
  rw [df_aff_angle, diff_prod2]; rfl

lemma df_cuff_track (d : ℝ) (y : Cyl) (t : ℝ) :
    SmoothAt ⊤ (fun s => (y.1 - d*s, y.2)) t ∧
      diff (fun s => (y.1 - d*s, y.2)) t 1 = (-d,0) := by
  have h : SmoothAt ⊤ (fun s => y.1 - d*s) t := SmoothAt.of_contDiff (by fun_prop)
  refine ⟨h.prodMk smoothAt_const, ?_⟩
  rw [diff_prodMk (h.of_le le_top) smoothAt_const, diff_const, diff_selfModel]
  refine Prod.ext ?_ rfl
  change fderiv ℝ (fun s => y.1 - d*s) t 1 = -d
  simp

end Yamabe.Surgery.ProductGeometry.Shear
end

/-!
## Paths determine the flow given uniqueness
-/

namespace Yamabe.Surgery.ProductGeometry.Shear

open Set Filter Topology Manifolds

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] public def Solves (V : X → E) (γ : ℝ → X) (t : ℝ) : Prop :=
  SmoothAt 1 γ t ∧ diff γ t 1 = V (γ t)

/-- Uniqueness of germs given initial condition. -/
@[expose] public def UniquePath (V : X → E) : Prop :=
  ∀ {t : ℝ} {γ δ : ℝ → X}, (∀ᶠ s in 𝓝 t, Solves V γ s) →
    (∀ᶠ s in 𝓝 t, Solves V δ s) → γ t = δ t → γ =ᶠ[𝓝 t] δ

variable [T2Space X] {V : X → E}

public lemma UniquePath.endpoint (hu : UniquePath V) (t : ℝ) (γ : ℝ → X)
    (hγ : ∀ r ∈ uIcc 0 t, ∀ᶠ s in 𝓝 r, Solves V γ s) :
    flow V (t, γ 0) = γ t := by
  have h : ∃ y, reaches V (t, γ 0) y := ⟨_, γ, rfl, rfl, hγ⟩
  obtain ⟨δ, hd, he, hδ⟩ := Classical.choose_spec h
  rw [flow, dite_eq_left h, ← he]
  refine (isPreconnected_uIcc.induction₂ (fun r s => δ r = γ r ↔ δ s = γ s) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    left_mem_uIcc right_mem_uIcc).mp hd
  intro r hr
  have G := hγ r hr
  have D := hδ r hr
  apply eventually_nhdsWithin_of_eventually_nhds
  by_cases eq : δ r = γ r
  · exact (hu D G eq).mono fun _ he' => iff_of_true eq he'
  · have hc := (D.self_of_nhds.1.continuousAt.prodMk_nhds G.self_of_nhds.1.continuousAt)
    have ne : ∀ᶠ s in 𝓝 r, δ s ≠ γ s :=
      hc (isClosed_diagonal.isOpen_compl.mem_nhds eq)
    exact ne.mono fun _ he' => iff_of_false eq he'

public lemma UniquePath.family (hu : UniquePath V) {Y : Type*} [TopologicalSpace Y]
    (y : Y) (γ : Y → ℝ → X)
    (h : ∀ᶠ p in 𝓝 (0,y), Solves V (γ p.2) p.1) :
    ∀ᶠ p in 𝓝 (0,y), flow V (p.1, γ p.2 0) = γ p.2 p.1 := by
  filter_upwards [ev_segment h.eventually_nhds] with p hp
  exact hu.endpoint p.1 _ (fun r hr =>
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually (hp r hr))

end Yamabe.Surgery.ProductGeometry.Shear

/-!
## Transfer paths and germs by charts
-/

namespace Yamabe.Surgery.ProductGeometry.Shear

open Manifolds Filter Topology

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X ⊤]
variable {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel Y ⊤]

variable {V : X → E} {W : Y → F} {f : X → Y} {x : X}

public lemma Solves.map {γ : ℝ → X} {t : ℝ}
    (h : Solves V γ t) (hf : SmoothAt ⊤ f (γ t))
    (hf' : diff f (γ t) (V (γ t)) = W (f (γ t))) :
    Solves W (f ∘ γ) t := by
  have h1 := hf.of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)
  refine ⟨h1.comp h.1, ?_⟩
  rw [df_chain₁ h1 h.1, h.2]
  exact hf'

private lemma Solves.rev {γ : ℝ → X} {t s : ℝ} (h : Solves V γ (t - s)) :
    Solves (-V) (γ ∘ (t - ·)) s := by
  have hs : SmoothAt 1 (t - ·) s := SmoothAt.of_contDiff (by fun_prop)
  refine ⟨h.1.comp hs, ?_⟩
  have hd : diff (t - ·) s 1 = -1 := by simp [diff_selfModel]
  rw [df_chain₁ h.1 hs, hd, map_neg, h.2]
  rfl

public lemma UniquePath.backward [T2Space X] (hu : UniquePath (-V))
    {P : Type*} [TopologicalSpace P] (p : P) (γ : P → ℝ → X)
    (h : ∀ᶠ z in 𝓝 (0,p), Solves V (γ z.2) z.1) :
    ∀ᶠ z in 𝓝 (0,p), flow (-V) (z.1, γ z.2 z.1) = γ z.2 0 := by
  have hshift : Tendsto (fun z : ℝ × ℝ × P => (z.2.1 - z.1, z.2.2))
      (𝓝 (0,0,p)) (𝓝 (0,p)) := by
    have hc : ContinuousAt (fun z : ℝ × ℝ × P => (z.2.1 - z.1, z.2.2)) (0,0,p) := by fun_prop
    simpa using hc.tendsto
  have hr := hu.family (0,p) (fun z => γ z.2 ∘ (z.1 - ·))
    ((hshift.eventually h).mono (fun _ h' => h'.rev))
  filter_upwards [(continuousAt_fst.prodMk_nhds continuousAt_id).eventually hr] with z hz
  simpa using hz

private lemma inverse_field {g : Y → X} (hi : LocalInverseAt ⊤ f g x)
    (hV : ∀ᶠ z in 𝓝 x, diff f z (V z) = W (f z)) :
    ∀ᶠ y in 𝓝 (f x), diff g y (W y) = V (g y) := by
  have hc : Tendsto g (𝓝 (f x)) (𝓝 x) := by
    simpa only [hi.left.self_of_nhds] using hi.inv_smoothAt.continuousAt.tendsto
  filter_upwards [hi.right, hc.eventually hV, hc.eventually hi.smoothAt.eventually,
    hi.inv_smoothAt.eventually, hc.eventually hi.left.eventually_nhds]
    with y he hv hf hg hgf
  have eq := df_chain (he.symm ▸ hg : SmoothAt ⊤ g (f (g y))) hf (V (g y))
  rw [diff_congr (show g ∘ f =ᶠ[𝓝 (g y)] id from hgf), df_id, hv, he] at eq
  exact eq.symm

public lemma transfer_unique (hf : LocalDiffeomorphismAt ⊤ f x)
    (hV : ∀ᶠ z in 𝓝 x, diff f z (V z) = W (f z))
    {t : ℝ}
    (hu : ∀ γ δ : ℝ → X, (∀ᶠ s in 𝓝 t, Solves V γ s) → (∀ᶠ s in 𝓝 t, Solves V δ s) →
      γ t = x → δ t = x → γ =ᶠ[𝓝 t] δ)
    {γ δ : ℝ → Y}
    (hγ : ∀ᶠ s in 𝓝 t, Solves W γ s)
    (hδ : ∀ᶠ s in 𝓝 t, Solves W δ s)
    (hγt : γ t = f x) (hδt : δ t = f x) : γ =ᶠ[𝓝 t] δ := by
  obtain ⟨g, hi⟩ := hf
  have path {α} (hα : ∀ᶠ s in 𝓝 t, Solves W α s) (ht : α t = f x) :
      (∀ᶠ s in 𝓝 t, Solves V (g ∘ α) s) ∧
      (g ∘ α) t = x ∧ α =ᶠ[𝓝 t] f ∘ (g ∘ α) := by
    have hc : Tendsto α (𝓝 t) (𝓝 (f x)) := ht ▸ hα.self_of_nhds.1.continuousAt
    refine ⟨?_, by simp only [Function.comp_apply, ht, hi.left.self_of_nhds],
      (hc.eventually hi.right).mono (fun _ h => h.symm)⟩
    filter_upwards [hα, hc.eventually hi.inv_smoothAt.eventually, hc.eventually (inverse_field hi hV)]
      with s hs hg h
    exact hs.map hg h
  obtain ⟨sγ,eγ,iγ⟩ := path hγ hγt
  obtain ⟨sδ,eδ,iδ⟩ := path hδ hδt
  exact iγ.trans (((hu _ _ sγ sδ eγ eδ).fun_comp f).trans iδ.symm)

omit [RegularModel X ⊤] [RegularModel Y ⊤] in
public lemma descend (hf : LocalDiffeomorphismAt ⊤ f x) {H : ℝ × Y → Y} {P : ℝ × Y → Prop}
    (h : SmoothAt ⊤ (fun z => H (z.1, f z.2)) (0,x))
    (hP : SmoothAt ⊤ H (0,f x) → ∀ᶠ z in 𝓝 (0,x), P (z.1, f z.2)) :
    SmoothAt ⊤ H (0,f x) ∧ (∀ᶠ z in 𝓝 (0, f x), P z) := by
  obtain ⟨g, hi⟩ := hf
  let G (z : ℝ × Y) := (z.1, g z.2)
  have hg : SmoothAt ⊤ G (0,f x) := smoothAt_fst.prodMk (hi.inv_smoothAt.comp_of_eq smoothAt_snd rfl)
  have eq : G (0,f x) = (0,x) := Prod.ext rfl hi.left.self_of_nhds
  have he := (continuousAt_snd (p := ((0:ℝ), f x))).eventually hi.right
  have hH : SmoothAt ⊤ H (0,f x) := by
    refine (h.comp_of_eq hg eq).congr_of_eventuallyEq ?_
    filter_upwards [he] with z hz
    exact congrArg H (Prod.ext rfl hz.symm)
  refine ⟨hH, ?_⟩
  · filter_upwards [he, hg.continuousAt.eventually (eq.symm ▸ hP hH)] with z hz hzP
    simpa only [G, hz] using hzP

end Yamabe.Surgery.ProductGeometry.Shear

/-!
## Hamiltonian fields in Darboux charts
-/

namespace Yamabe.Surgery.ProductGeometry.Shear

open Manifolds Filter Topology Function
open scoped ContDiff

/-- A linear map identifies the target area with standard determinant. -/
@[expose] public def Sends (w : Alternating Plane ℝ 2) (L : Plane →L[ℝ] Plane) : Prop :=
  ∀ u v, w ![L u,L v] = det u v

private lemma det_ext {u v : Plane} (h : ∀ z, det u z = det v z) : u = v :=
  Prod.ext (by simpa [det] using h (0,1)) (by simpa [det] using h (1,0))

section
variable {b : Alternating Plane ℝ 2} {L : Plane →L[ℝ] Plane}

public lemma Sends.surjective (h : Sends b L) : Surjective L := by
  apply L.toLinearMap.surjective_of_injective
  intro u v he
  change L u = L v at he
  exact det_ext (fun z => by rw [← h, ← h, he])

end

variable {X : Type*} [TopologicalSpace X] [Space X] [Model X (ℝ × ℝ)]
variable {w : X → Alternating (ℝ × ℝ) ℝ 2} {a : X → UnitAddCircle}

public lemma Sends.field_eq {x : X} {L : Plane →L[ℝ] Plane} (h : Sends (w x) L)
    {v : Plane} (hv : ∀ u, det v u = -(diff a x (L u))) :
    L v = field w a x := by
  have hv' (z : Plane) : w x ![L v,z] = -(diff a x z) := by
    obtain ⟨u,rfl⟩ := h.surjective z
    rw [h v u, hv u]
  have he : ∀ z, w x ![field w a x,z] = -(diff a x z) :=
    Classical.epsilon_spec (p := fun y => ∀ z, w x ![y,z] = -(diff a x z)) ⟨_, hv'⟩
  obtain ⟨u,hu⟩ := h.surjective (field w a x)
  have : v = u := det_ext (fun z => by rw [hv z, ← h u z, hu, he])
  rw [this, hu]

/-- Chart data at a point; A is an angle coordinate for a. -/
public structure DarAt (w : X → Alternating Plane ℝ 2) (a : X → UnitAddCircle)
    (f : Plane → X) (c : UnitAddCircle) (A : Plane → ℝ) (z : Plane) : Prop where
  sa : SmoothAt ⊤ f z
  sends : Sends (w (f z)) (diff f z)
  angle : (A z : UnitAddCircle) + c = a (f z)
  da : ∀ u, fderiv ℝ A z u = diff a (f z) (diff f z u)
  smooth : ContDiffAt ℝ ∞ A z

variable {f : Plane → X} {c : UnitAddCircle} {A : Plane → ℝ} {z : Plane}

public lemma DarAt.map_field (h : DarAt w a f c A z) :
    diff f z (ham A z) = field w a (f z) :=
  h.sends.field_eq (fun u => by rw [det_ham, h.da])

variable [RegularModel X ⊤]

public lemma Darboux.chart (hw : Darboux w) (ha : Smooth ⊤ a) (y : X) :
    ∃ f z c A, f z = y ∧ LocalDiffeomorphismAt ⊤ f z ∧
      ∀ᶠ t in 𝓝 z, DarAt w a f c A t := by
  obtain ⟨f,z,rfl,hf,hf'⟩ := hw y
  let c := a (f z)
  refine ⟨f,z,c,coord c ∘ (a ∘ f),rfl,hf,?_⟩
  obtain ⟨g,hg⟩ := hf
  have hc : SmoothAt ⊤ (coord c) (a (f z)) := smoothWithin_coord_circle (by simp [c])
  have ht := ((ha _).comp hg.smoothAt).continuousAt
  filter_upwards [hf', hg.smoothAt.eventually, ht.eventually hc.eventually,
    ht.eventually (df_coord_angle c)] with t hs hf hc hd
  have h := (ha (f t)).comp hf
  refine ⟨hf, hs, ?_, ?_, (hc.comp h).contDiffAt⟩
  · simp [coord_circle]
  · intro u
    rw [← diff_selfModel]
    exact (df_chain hc h u).trans ((hd _).trans (df_chain (ha (f t)) hf u))

public lemma Darboux.field_neg (hw : Darboux w) (ha : Smooth ⊤ a) :
    field w (-a) = -field w a := by
  funext y
  obtain ⟨f,z,c,A,rfl,-,hz⟩ := hw.chart ha y
  have h := hz.self_of_nhds
  change field w (-a) (f z) = -field w a (f z)
  rw [← h.map_field, ← map_neg]
  refine (h.sends.field_eq ?_).symm
  intro u
  have hd : diff (-a) (f z) (diff f z u) = -fderiv ℝ A z u :=
    (df_chain (neg_angle (a (f z))) (ha (f z)) (diff f z u)).trans
      ((df_neg_angle _ _).trans (congrArg Neg.neg (h.da u).symm))
  rw [hd, ← det_ham]
  simp [det]
  ring

private lemma deriv_of_solves {V : Plane → Plane} {γ : ℝ → Plane} {t : ℝ}
    (h : Solves V γ t) :
    HasDerivAt γ (V (γ t)) t := by
  have hd := (h.1.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
  rw [← h.2]
  exact (diff_selfModel γ t).symm ▸ hd

public lemma Darboux.uniquePath (hw : Darboux w) (ha : Smooth ⊤ a) : UniquePath (field w a) := by
  intro t γ δ hg hd he
  obtain ⟨f,z,c,A,hz,hf,h⟩ := hw.chart ha (γ t)
  refine transfer_unique hf (h.mono fun _ h' => h'.map_field) ?_
    hg hd hz.symm (he.symm.trans hz.symm)
  intro α β ha hb ha' hb'
  exact germ_unique (ha'.symm ▸ ((contDiffAt_ham h.self_of_nhds.smooth).of_le (by simp)))
    (ha.mono fun _ => deriv_of_solves) (hb.mono fun _ => deriv_of_solves)
    (ha'.trans hb'.symm)

end Yamabe.Surgery.ProductGeometry.Shear

/-!
## Local Hamiltonian flow on a surface
-/

namespace Yamabe.Surgery.ProductGeometry.Shear

open Manifolds Filter Topology
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] [Space X] [Model X (ℝ × ℝ)]
variable {w : X → Alternating (ℝ × ℝ) ℝ 2} {a : X → UnitAddCircle}

/-- Conservation and reversibility at a point, in time × space. -/
public structure Conserves (w : X → Alternating Plane ℝ 2) (a : X → UnitAddCircle)
    (p : ℝ × X) : Prop where
  angle : a (hflow w a p) = a p.2
  area (u v : ℝ × Plane) :
    w (hflow w a p) ![diff (hflow w a) p u, diff (hflow w a) p v] =
      w p.2 ![u.2,v.2] - (u.1 * diff a p.2 v.2 - v.1 * diff a p.2 u.2)
  back : hflow w (-a) (p.1, hflow w a p) = p.2

variable [RegularModel X ⊤]
variable {f : Plane → X} {c : UnitAddCircle} {A : Plane → ℝ}
variable {F : ℝ × Plane → Plane}

/-- Transfer the determinant identity to a point via the germ relation between flows. -/
private lemma area_transfer {p : ℝ × Plane}
    (hx : DarAt w a f c A p.2)
    (hy : DarAt w a f c A (F p))
    (hd : ∀ u v, det (fderiv ℝ F p u) (fderiv ℝ F p v) =
      det u.2 v.2 - (u.1 * fderiv ℝ A p.2 v.2 - v.1 * fderiv ℝ A p.2 u.2))
    (he : hflow w a ∘ (fun r => (r.1,f r.2)) =ᶠ[𝓝 p] f ∘ F)
    (hF : SmoothAt ⊤ F p)
    (hH : SmoothAt ⊤ (hflow w a) (p.1,f p.2))
    (u v : ℝ × Plane) :
    w (hflow w a (p.1,f p.2))
      ![diff (hflow w a) (p.1,f p.2) u, diff (hflow w a) (p.1,f p.2) v] =
    w (f p.2) ![u.2,v.2] - (u.1 * diff a (f p.2) v.2 - v.1 * diff a (f p.2) u.2) := by
  obtain ⟨s,u⟩ := u
  obtain ⟨t,v⟩ := v
  obtain ⟨u,rfl⟩ := hx.sends.surjective u
  obtain ⟨v,rfl⟩ := hx.sends.surjective v
  have rel (s u) : diff (hflow w a) (p.1,f p.2) (s,diff f p.2 u) =
      diff f (F p) (fderiv ℝ F p (s,u)) := by
    have hmap : SmoothAt ⊤ (fun r => (r.1,f r.2)) p :=
      smoothAt_fst.prodMk (hx.sa.comp smoothAt_snd)
    have eq := (df_chain (x := p) (f := fun r => (r.1,f r.2)) hH hmap (s,u)).symm
    rw [df_over hx.sa, diff_congr he, df_chain hy.sa hF] at eq
    rw [← diff_selfModel]
    exact eq
  have hey : hflow w a (p.1,f p.2) = f (F p) := he.self_of_nhds
  simp only
  rw [hey, rel, rel, hy.sends _ _, hd, hx.sends _ _, hx.da, hx.da]

private lemma solves_of_deriv {V : Plane → Plane} {γ : ℝ → Plane} {t : ℝ}
    (h : SmoothAt ⊤ γ t) (hd : HasDerivAt γ (V (γ t)) t) :
    Solves V γ t := by
  refine ⟨h.of_le le_top, ?_⟩
  have ha := (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
  exact (DFunLike.congr_fun (diff_selfModel γ t) 1).trans (ha.unique hd)

omit [Model X (ℝ × ℝ)] [RegularModel X ⊤] in
public lemma angle_neg_smooth (ha : Smooth ⊤ a) : Smooth ⊤ (-a) :=
  fun x => (neg_angle (a x)).comp (ha x)

variable [T2Space X]

public theorem Darboux.local_hflow (hw : Darboux w) (ha : Smooth ⊤ a) (x : X) :
    SmoothAt ⊤ (hflow w a) (0,x) ∧ (∀ᶠ p in 𝓝 (0,x), Conserves w a p) := by
  obtain ⟨f,z,c,A,rfl,hf,h⟩ := hw.chart ha x
  have hA := h.mono fun _ hd => hd.smooth
  obtain ⟨F,hF⟩ := local_flow (hA.mono fun _ => contDiffAt_ham)
  have hz : F (0,z) = z := hF.self_of_nhds.2.1
  have sa : SmoothAt ⊤ F (0,z) := SmoothAt.of_eventually_contDiffAt (hF.mono fun _ hf => hf.1)
  have hc := sa.continuousAt.tendsto
  rw [hz] at hc
  let γ (y : Plane) (t : ℝ) := f (F (t,y))
  have path : ∀ᶠ p in 𝓝 (0,z), Solves (field w a) (γ p.2) p.1 := by
    filter_upwards [hF, sa.eventually, hc.eventually h] with ⟨t,y⟩ hf sa hd
    have hs : Solves (ham A) (fun s => F (s,y)) t :=
      solves_of_deriv (sa.comp_of_eq (smoothAt_id.prodMk smoothAt_const) rfl) hf.2.2
    exact hs.map hd.sa hd.map_field
  have he : hflow w a ∘ (fun p => (p.1,f p.2)) =ᶠ[𝓝 (0,z)] f ∘ F := by
    filter_upwards [UniquePath.family (hw.uniquePath ha) z γ path, hF] with p hp hf
    have e : γ p.2 0 = f p.2 := congrArg f hf.2.1
    rw [e] at hp
    exact hp
  have hu : UniquePath (-field w a) := by
    rw [← hw.field_neg ha]
    exact hw.uniquePath (angle_neg_smooth ha)
  refine descend hf ?_ ?_
  · exact (h.self_of_nhds.sa.comp_of_eq sa hz).congr_of_eventuallyEq he
  intro hs
  have hs' : ∀ᶠ p in 𝓝 ((0:ℝ),z), SmoothAt ⊤ (hflow w a) (p.1,f p.2) :=
    (continuousAt_fst.prodMk_nhds
      (h.self_of_nhds.sa.continuousAt.comp continuousAt_snd)).eventually hs.eventually
  filter_upwards [he.eventually_nhds, sa.eventually, continuousAt_snd.eventually h,
    hc.eventually h, conservation hA hF, hs', UniquePath.backward hu z γ path, hF]
    with p he sa hx hy hd hs hb hF
  have eq : hflow w a (p.1, f p.2) = f (F p) := he.self_of_nhds
  refine ⟨?_, area_transfer hx hy hd.2 he sa hs, ?_⟩
  · change a (hflow w a _) = a (f p.2)
    rw [eq, ← hx.angle, ← hy.angle, hd.1]
  · rw [eq]
    unfold hflow
    rw [hw.field_neg ha]
    exact hb.trans (congrArg f hF.2.1)

end Yamabe.Surgery.ProductGeometry.Shear

/-!
## Shear as seam transition: inversion and cuff formula
-/

namespace Yamabe.Surgery.ProductGeometry.Shear

open Manifolds Filter Topology

variable {X : Type*} [TopologicalSpace X] [Space X] [Model X (ℝ × ℝ)]
variable {w : X → Alternating (ℝ × ℝ) ℝ 2} {a : X → UnitAddCircle}

variable [RegularModel X ⊤] [T2Space X]

public lemma smoothAt_shear (hw : Darboux w) (ha : Smooth ⊤ a) {z : Collar X} (hz : z.1.1 = 0) :
    SmoothAt ⊤ (shear w a) z :=
  (smoothAt_fst.fst.prodMk
    ((add_angle _).comp (smoothAt_fst.snd.prodMk ((ha _).comp smoothAt_snd)))).prodMk
    ((hw.local_hflow ha z.2).1.comp_of_eq (smoothAt_fst.fst.prodMk smoothAt_snd) (Prod.ext hz rfl))

private lemma shear_left (hw : Darboux w) (ha : Smooth ⊤ a) {z : Collar X} (hz : z.1.1 = 0) :
    ∀ᶠ y in 𝓝 z, shear w (-a) (shear w a y) = y := by
  have ht : Tendsto (fun y : Collar X => (y.1.1, y.2)) (𝓝 z) (𝓝 (0,z.2)) := by
    rw [← hz]
    exact continuousAt_fst.fst.prodMk_nhds continuousAt_snd
  filter_upwards [ht.eventually (hw.local_hflow ha z.2).2] with y hy
  refine Prod.ext (Prod.ext rfl ?_) hy.back
  change y.1.2 + a y.2 + -a (hflow w a (y.1.1,y.2)) = y.1.2
  rw [hy.angle]
  exact add_neg_cancel_right _ _

omit [T2Space X] in
public lemma cuff_da (ha : Smooth ⊤ a) {f : Cyl → X} {d : ℤ} {c : UnitAddCircle} {z : Cyl}
    (hf : SmoothAt ⊤ f z) (hfa : ∀ᶠ y in 𝓝 z, a (f y) = d • y.2 + c) (v : Plane) :
    diff a (f z) (diff f z v) = d * v.2 := by
  rw [← df_chain (ha (f z)) hf,
    diff_congr (show a ∘ f =ᶠ[𝓝 z] (fun y => d • y.2 + c) from hfa)]
  exact df_cuff_angle d c z v

public lemma hflow_cuff (hw : Darboux w) (ha : Smooth ⊤ a)
    (f : Cyl → X) (d : ℤ) (c : UnitAddCircle) {z : Cyl}
    (hf : SmoothAt ⊤ f z) (hfw : ∀ᶠ y in 𝓝 z, Sends (w (f y)) (diff f y))
    (hfa : ∀ᶠ y in 𝓝 z, a (f y) = d • y.2 + c) :
    ∀ᶠ p in 𝓝 ((0:ℝ),z),
      hflow w a (p.1, f p.2) = f (p.2.1 - d * p.1, p.2.2) := by
  let γ (y : Cyl) (t : ℝ) : Cyl := (y.1 - d * t, y.2)
  have hc : Tendsto (fun p => γ p.2 p.1) (𝓝 ((0:ℝ),z)) (𝓝 z) := by
    have h : ContinuousAt (fun p => γ p.2 p.1) ((0:ℝ),z) := by unfold γ; fun_prop
    simpa [γ] using h.tendsto
  have path : ∀ᶠ p in 𝓝 (0,z), Solves (field w a) (f ∘ γ p.2) p.1 := by
    filter_upwards [hc.eventually hf.eventually, hc.eventually hfw,
      hc.eventually hfa.eventually_nhds] with p hf hw hfa
    have hs : Solves (fun _ => (-(d : ℝ), (0 : ℝ))) (γ p.2) p.1 :=
      ⟨(df_cuff_track _ _ _).1.of_le le_top, (df_cuff_track _ _ _).2⟩
    refine hs.map hf (hw.field_eq (fun u => ?_))
    rw [cuff_da ha hf hfa]
    simp [det]
  filter_upwards [UniquePath.family (hw.uniquePath ha) z (fun y => f ∘ γ y) path] with p hp
  simpa [γ, hflow] using hp

public theorem geometry (X : Type*) [TopologicalSpace X] [Space X] [Model X (ℝ × ℝ)]
    [RegularModel X ⊤] [T2Space X] : Geometry X := by
  constructor
  · intro w a hw ha x hx
    have hn := angle_neg_smooth ha
    have hx' : (shear w a x).1.1 = 0 := hx
    refine ⟨smoothAt_shear hw ha hx, smoothAt_shear hw hn hx', shear_left hw ha hx, ?_⟩
    simpa only [neg_neg] using shear_left hw hn hx'
  · intro w a hw ha f d c x hx hf hfw hfa
    have ht : Tendsto (fun z : Cyl × Cyl => (z.1.1, z.2)) (𝓝 x) (𝓝 (0,x.2)) := by
      rw [← hx]
      exact continuousAt_fst.fst.prodMk_nhds continuousAt_snd
    obtain ⟨_,h⟩ := hf
    filter_upwards [ht.eventually (hflow_cuff hw ha f d c h.smoothAt hfw hfa),
      continuousAt_snd.eventually hfa] with z hflow ha
    exact Prod.ext (Prod.ext rfl (congrArg (z.1.2 + ·) ha)) hflow

end Yamabe.Surgery.ProductGeometry.Shear

end OAI
