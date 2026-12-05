module

public import OAI.Yamabe.Surgery.Pants.GeometryIdentities
import OAI.Yamabe.Surgery.Pants.Surface
import OAI.Yamabe.Surgery.Pants.CollarTopology
import OAI.Yamabe.Surgery.Klein.MetricForm
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.AtlasLocalCharts

namespace OAI

/-!
# Metric and area of the reference pants

* Descend tensors across the seam. This uses the reflection formulas
  (`Klein.g_reflect`, `area_reflect`) including sign used on the back.
* Symmetry formulas
* Smoothness and positivity
* Area form density matches metric volume
* Fermi chart formulas
-/

noncomputable section
namespace Yamabe.Surgery.Pants.MetricGeometry
open Manifolds Klein Filter Topology
local notation "B" => ℝ × ℝ

/-! ## Descending the tensors -/

private theorem pt_mem_W (y : Pants) : y.coordinate ∈ W :=
  half_subset_W y.coordinate_mem

private theorem diff_pick (y : Pants) :
    diff (panel (pick y)) y.coordinate = .id ℝ _ := by
  have h := diffWithin_inverseCoord_self y
  rw [coord_self, ctgt_eq, diffWithin_of_mem _ (isOpen_W.mem_nhds (pt_mem_W y))] at h
  exact h

private theorem compatible (b : Bool) {x : B} (hx : x ∈ W)
    {y : Pants} (he : panel b x = y)
    (u v : B) :
    g y.coordinate (diff (panel b) x u) (diff (panel b) x v) = g x u v ∧
    (if pick y then -1 else 1 : ℝ) *
      Klein.area y.coordinate (diff (panel b) x u) (diff (panel b) x v) =
        (if b then -1 else 1 : ℝ) * Klein.area x u v := by
  have he' : panel b x = panel (pick y) y.coordinate := he.trans (panel_pick_coordinate y).symm
  by_cases h : b = pick y
  · subst b
    rw [injOn_panel _ hx (pt_mem_W y) he', diff_pick]
    exact ⟨rfl, rfl⟩
  have hb : (!pick y) = b := by
    revert h; cases b <;> cases pick y <;> decide
  obtain ⟨i, hi, href⟩ := panel_overlap h hx (pt_mem_W y) he'
  have hd := W_subset_D hx
  have germ : panel b =ᶠ[𝓝 x] panel (pick y) ∘ reflect i := by
    filter_upwards [isOpen_W.mem_nhds hx,
      (contDiffAt_toSeam i hd).continuousAt.fst.eventually (gt_mem_nhds hi)] with z hz hiz
    rw [Function.comp_apply, panel_reflect _ hz hiz, hb]
  have hsa : SmoothAt ⊤ (reflect i) x := by
    refine SmoothAt.of_eventually_contDiffAt ?_
    filter_upwards [isOpen_D.mem_nhds hd] with z hz using contDiffAt_reflect _ hz
  rw [diff_congr germ, diff_comp ((smoothAt_panel _ (reflect_mem_W hx hi)).of_le le_top)
      (hsa.of_le le_top), diff_selfModel, ← href, diff_pick,
      ContinuousLinearMap.id_comp, href, g_reflect _ hd, area_reflect _ hd]
  refine ⟨rfl, ?_⟩
  rw [← hb]
  cases pick y <;> simp

public theorem panelMetric : PanelMetric metric := by
  refine panelMetric_of_exists ⟨fun y => gCLM y.coordinate, ?_⟩
  intro b x hx u v
  rw [gCLM_apply]
  exact (compatible b hx rfl u v).1

public theorem panelArea : PanelArea area := by
  refine panelArea_of_exists ⟨fun y => areaAlt (pick y) y.coordinate, ?_⟩
  intro b x hx u v
  rw [areaAlt_apply]
  exact (compatible b hx rfl u v).2

/-! ## Symmetry -/

private theorem diff_symm (σ b y) :
    diff (symm σ b) y = diff (panel (xor b (pick y))) (sym σ y.coordinate)
      ∘L fderiv ℝ (sym σ) y.coordinate := by
  have hm := (sym_mem_W σ _).mpr (pt_mem_W y)
  have hs : SmoothAt ⊤ (sym σ) y.coordinate := SmoothAt.of_contDiff (contDiff_sym σ)
  have h : symm σ b ∘ panel (pick y) =ᶠ[𝓝 y.coordinate] panel (xor b (pick y)) ∘ sym σ := by
    filter_upwards [isOpen_W.mem_nhds (pt_mem_W y)] with z hz using symm_panel _ _ _ hz
  have hd := diff_congr h
  rwa [diff_comp ((smoothAt_panel _ hm).of_le le_top) (hs.of_le le_top), diff_selfModel,
      diff_comp ((smooth_symm _ _ _).of_le le_top) ((smoothAt_panel _ (pt_mem_W y)).of_le le_top),
      diff_pick, ContinuousLinearMap.comp_id, panel_pick_coordinate] at hd

public theorem metric_symm (σ b y u v) :
    metric (symm σ b y) (diff (symm σ b) y u) (diff (symm σ b) y v) = metric y u v := by
  have h := symm_panel σ b (pick y) (pt_mem_W y)
  rw [panel_pick_coordinate] at h
  rw [h, diff_symm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    panelMetric _ _ ((sym_mem_W _ _).mpr (pt_mem_W y)), g_sym,
    ← panelMetric (pick y) y.coordinate (pt_mem_W y), panel_pick_coordinate, diff_pick]
  rfl

public theorem area_symm (σ b y u v) :
    area (symm σ b y) ![diff (symm σ b) y u, diff (symm σ b) y v] =
      (if b then -1 else 1 : ℝ) * sg σ * area y ![u, v] := by
  have h := symm_panel σ b (pick y) (pt_mem_W y)
  rw [panel_pick_coordinate] at h
  have h' := panelArea (pick y) _ (pt_mem_W y) u v
  rw [panel_pick_coordinate, diff_pick, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at h'
  rw [h, diff_symm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    panelArea _ _ ((sym_mem_W _ _).mpr (pt_mem_W y)), area_sym, h']
  cases b <;> cases pick y <;> simp

/-! ## Smoothness

This could also follow more abstractly via pullback descent in the vector
bundle API. Here we use that coordinates are already given by the panels.
-/

private theorem fr_eq {y z : Pants} (hz : z ∈ panel (pick y) '' W) (u : B) :
    (tangentBundle Pants).frame y z u = diff (panel (pick y)) (coord y z) u := by
  have hc : z ∈ chartSource y := by rwa [csrc_eq]
  have hi : (diff (coord y) z).IsInvertible := ⟨_, coe_coordDiff hc⟩
  have hf : (tangentBundle Pants).frame y z = (coordDiff y hc).symm := by
    unfold tangentBundle
    dsimp only
    rw [dite_eq_left hi]
    congr 1
    exact ContinuousLinearEquiv.ext <| funext fun v =>
      DFunLike.congr_fun (hi.choose_spec.trans (coe_coordDiff hc).symm) v
  have hd := coe_coordDiff_symm_plain hc
  have hw : coord y z ∈ W := unpanel_mem hz
  rw [ctgt_eq, diffWithin_of_mem _ (isOpen_W.mem_nhds hw)] at hd
  rw [hf]
  exact DFunLike.congr_fun hd u

private theorem metric_vsm : (tangentBundle Pants).gram.SmoothSection ⊤ metric := by
  intro y
  have hy := mem_panel_pick y
  have g : SmoothAt ⊤ gCLM (unpanel (pick y) y) :=
    SmoothAt.of_contDiffOn contDiffOn_gCLM (isOpen_D.mem_nhds (W_subset_D (unpanel_mem hy)))
  refine (g.comp (smoothAt_unpanel hy)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_panel _).mem_nhds hy] with z hz
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  change metric z ((tangentBundle Pants).frame y z u) ((tangentBundle Pants).frame y z v) = gCLM (coord y z) u v
  rw [fr_eq hz, fr_eq hz, gCLM_apply]
  have h := panelMetric (pick y) _ (unpanel_mem hz) u v
  rw [panel_unpanel hz] at h
  exact h

public theorem area_smooth : ((1 : VectorBundle Pants ℝ).forms 2).SmoothSection ⊤ area := by
  intro y
  have hy := mem_panel_pick y
  have g : SmoothAt ⊤ (areaAlt (pick y)) (unpanel (pick y) y) :=
    SmoothAt.of_contDiffOn (contDiffOn_areaAlt _) (isOpen_D.mem_nhds (W_subset_D (unpanel_mem hy)))
  refine (g.comp (smoothAt_unpanel hy)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_panel _).mem_nhds hy] with z hz
  ext v
  change area z (fun i => (tangentBundle Pants).frame y z (v i)) = areaAlt (pick y) (coord y z) v
  rw [areaAlt_apply]
  have h := panelArea (pick y) _ (unpanel_mem hz) (v 0) (v 1)
  rw [panel_unpanel hz] at h
  refine Eq.trans (congrArg _ ?_) h
  funext i
  rw [fr_eq hz]
  fin_cases i <;> rfl

/-! ## Fermi charts -/

private theorem localDiffeomorphismAt_fromCuff (i) (x : B) : LocalDiffeomorphismAt ⊤
    (fromCuff i) x := by
  have hD := isOpen_D.mem_nhds (fromCuff_mem_D i x)
  refine ⟨toCuff i, SmoothAt.of_contDiff (contDiff_fromCuff i), SmoothAt.of_eventually_contDiffAt ?_,
    Eventually.of_forall (toCuff_fromCuff i), ?_⟩
  · filter_upwards [hD] with z hz using contDiffAt_toCuff i hz
  · filter_upwards [hD] with z hz using fromCuff_toCuff i hz

private theorem localDiffeomorphismAt_fromSeam (i) (x : B) : LocalDiffeomorphismAt ⊤
    (fromSeam i) x := by
  have hD := isOpen_D.mem_nhds (fromSeam_mem_D i x)
  refine ⟨toSeam i, SmoothAt.of_contDiff (contDiff_fromSeam i), SmoothAt.of_eventually_contDiffAt ?_,
    Eventually.of_forall (toSeam_fromSeam i), ?_⟩
  · filter_upwards [hD] with z hz using contDiffAt_toSeam i hz
  · filter_upwards [hD] with z hz using fromSeam_toSeam i hz

/-- Shift and possibly negate the angle: accounts for the orientation sign on the back. -/
private def reang (b : Bool) (t : ℝ) (x : B) : B :=
  (x.1, (if b then -x.2 else x.2) + t)

private theorem localDiffeomorphismAt_reang (b t) (x : B) : LocalDiffeomorphismAt ⊤
    (reang b t) x := by
  have hs (s) (y : B) : SmoothAt ⊤ (reang b s) y :=
    SmoothAt.of_contDiff (by unfold reang; cases b <;> simp <;> fun_prop)
  refine ⟨reang b (if b then t else -t), hs t x, hs _ _, Eventually.of_forall fun y => ?_,
    Eventually.of_forall fun y => ?_⟩ <;> cases b <;> simp [reang]

private theorem diff_reang (b t) (x u : B) :
    diff (reang b t) x u = (u.1, if b then -u.2 else u.2) := by
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)
  rw [diff_selfModel]
  cases b
  · exact DFunLike.congr_fun (h₁.prodMk (h₂.add_const t)).fderiv u
  · exact DFunLike.congr_fun (h₁.prodMk (h₂.neg.add_const t)).fderiv u

private theorem fermi_fromCuff (b i t) {x : B} (hx : fromCuff i (reang b t x) ∈ W) :
    FermiChart ((panel b ∘ fromCuff i) ∘ reang b t) x := by
  have hp := localDiffeomorphismAt_panel b hx
  have hf := localDiffeomorphismAt_fromCuff i (reang b t x)
  have hr := localDiffeomorphismAt_reang b t x
  have hd (u) : diff ((panel b ∘ fromCuff i) ∘ reang b t) x u =
      diff (panel b) (fromCuff i (reang b t x)) (fderiv ℝ (fromCuff i) (reang b t x)
        (u.1, if b then -u.2 else u.2)) := by
    rw [diff_comp ((hp.comp hf).smoothAt.of_le le_top) (hr.smoothAt.of_le le_top),
      diff_comp (hp.smoothAt.of_le le_top) (hf.smoothAt.of_le le_top), diff_selfModel,
      ContinuousLinearMap.comp_apply, diff_reang, ContinuousLinearMap.comp_apply]
  refine ⟨(hp.comp hf).comp hr, ?_, ?_⟩
  · intro u v
    rw [hd, hd, Function.comp_apply, Function.comp_apply, panelMetric _ _ hx, g_fromCuff]
    cases b <;> simp [reang] <;> ring
  · intro u v
    rw [hd, hd, Function.comp_apply, Function.comp_apply, panelArea _ _ hx, area_fromCuff]
    cases b <;> simp [det]
    ring

public theorem exists_fermiChart (y : Pants) :
    ∃ f x, f x = y ∧ ∀ᶠ z in 𝓝 x, FermiChart f z := by
  let x := reang (pick y) 0 (toCuff 0 y.coordinate)
  have hx : fromCuff 0 (reang (pick y) 0 x) = y.coordinate := by
    have hi (b) (z) : reang b 0 (reang b 0 z) = z := by cases b <;> simp [reang]
    rw [hi, fromCuff_toCuff _ (W_subset_D (pt_mem_W y))]
  refine ⟨(panel (pick y) ∘ fromCuff 0) ∘ reang (pick y) 0, x,
    by rw [Function.comp_apply, Function.comp_apply, hx, panel_pick_coordinate], ?_⟩
  have hm : fromCuff 0 (reang (pick y) 0 x) ∈ W := hx.symm ▸ pt_mem_W y
  have hc := ((localDiffeomorphismAt_fromCuff 0 _).comp (localDiffeomorphismAt_reang (pick y) 0 x)).smoothAt.continuousAt
  filter_upwards [hc.eventually (isOpen_W.eventually_mem hm)] with z hz using fermi_fromCuff _ _ _ hz

public theorem seamChart_fermiChart (i) {x : B} (hx : x ∈ seamDomain) :
    FermiChart (seamChart i) x := by
  have hm := fromSeam_mem i hx
  have hp := localDiffeomorphismAt_panel false hm
  have he := localDiffeomorphismAt_fromSeam i (-x)
  have hr : LocalDiffeomorphismAt ⊤ (fun z : B => -z) x := LocalDiffeomorphismAt.cle (ContinuousLinearEquiv.neg ℝ (M := B))
  have hd (u) : diff (seamChart i) x u =
      diff (panel false) (fromSeam i (-x)) (fderiv ℝ (fromSeam i) (-x) (-u)) := by
    change diff ((panel false ∘ fromSeam i) ∘ (fun z => -z)) x u = _
    rw [diff_comp ((hp.comp he).smoothAt.of_le le_top) (hr.smoothAt.of_le le_top)]
    rw [diff_comp (hp.smoothAt.of_le le_top) (he.smoothAt.of_le le_top), diff_selfModel, diff_selfModel,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      (show HasFDerivAt (fun z => -z) _ x from (hasFDerivAt_id x (𝕜 := ℝ)).neg).fderiv]
    rfl
  refine ⟨(hp.comp he).comp hr, ?_, ?_⟩
  · intro u v
    rw [hd, hd, seamChart, panelMetric _ _ hm, g_fromSeam]
    simp
    ring
  · intro u v
    rw [hd, hd, seamChart, panelArea _ _ hm, area_fromSeam]
    simp [det]

local notation "A" => AddCircle (1 : ℝ)

public theorem cuffL_fermiChart (i) {x : B} (hx : |x.1| < width) :
    FermiChart (cuffL i) x := by
  obtain ⟨b,t,ht,hxt⟩ := exists_cAngle i x.2
  let r := t - if b then -x.2 else x.2
  have hex : reang b r x = (x.1,t) := by simp [reang, r]
  have he : cuffL i =ᶠ[𝓝 x] ((panel b ∘ fromCuff i) ∘ reang b r) := by
    have h := cuff_panel_local i b (x.1,t) hx ht
    rw [← hex] at h
    filter_upwards [(localDiffeomorphismAt_reang b r x).smoothAt.continuousAt.eventually h] with z hz
    rw [Function.comp_apply, Function.comp_apply, ← hz]
    have ha : cAngle b i (reang b r z).2 = cAngle b i t + z.2 - x.2 := by
      unfold cAngle reang
      dsimp only [r]
      split <;> ring
    rw [ha, AddCircle.coe_sub, AddCircle.coe_add, ← hxt, add_sub_cancel_left]
    rfl
  have hf := fermi_fromCuff b i r (x := x) (by rw [hex]; exact half_subset_W (fromCuff_half _ _ _ hx ht))
  refine ⟨hf.la.congr he, ?_, ?_⟩
  · intro u v
    rw [diff_congr he, he.eq_of_nhds]
    exact hf.metric_eq u v
  · intro u v
    rw [diff_congr he, he.eq_of_nhds]
    exact hf.area_eq u v

private theorem transfer (i) {x : ℝ × A} (hx : |x.1| < width) :
    cuff i x = cuffL i (x.1, circleLog x.2) ∧ diff (cuff i) x = diff (cuffL i) (x.1, circleLog x.2) := by
  have he : cuff i = cuffL i ∘ (reang false (circleLog x.2) ∘ coord x) := by
    funext z
    rw [Function.comp_apply, Function.comp_apply, cuffL]
    rw [coord_prod, Prod.map_apply, coord_circle]
    change cuff i z = cuff i (z.1, ((circleLog (z.2 - x.2) + circleLog x.2 : ℝ) : A))
    rw [AddCircle.coe_add, coe_circleLog, coe_circleLog, sub_add_cancel]
  have hx' : reang false (circleLog x.2) (coord x x) = (x.1, circleLog x.2) := by
    rw [coord_prod, Prod.map_apply, coord_circle]
    simp [reang]
    rfl
  rw [he]
  constructor
  · rw [Function.comp_apply, Function.comp_apply, hx']
  · have hc := smoothAt_coord_self (n := 1) x
    have hr := ((localDiffeomorphismAt_reang false (circleLog x.2) (coord x x)).smoothAt.of_le (show 1 ≤ ⊤ from le_top))
    rw [diff_comp _ (hr.comp hc), diff_comp hr hc, diff_coord_self, Function.comp_apply, hx']
    · refine ContinuousLinearMap.ext fun u => ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, diff_reang]
      rfl
    · rw [Function.comp_apply, hx']
      exact (cuffL_fermiChart i hx).la.smoothAt.of_le le_top

public theorem metric_cuff (i) {x : ℝ × A} (hx : |x.1| < width) (u v) :
    metric (cuff i x) (diff (cuff i) x u) (diff (cuff i) x v) =
    u.1 * v.1 / (x.1 ^ 2 + C ^ 2) + u.2 * v.2 * (x.1 ^ 2 + C ^ 2) := by
  rw [(transfer i hx).1, (transfer i hx).2]
  exact (cuffL_fermiChart i hx).metric_eq u v

public theorem area_cuff (i) {x : ℝ × A} (hx : |x.1| < width) (u v) :
    area (cuff i x) ![diff (cuff i) x u, diff (cuff i) x v] = u.1 * v.2 - u.2 * v.1 := by
  rw [(transfer i hx).1, (transfer i hx).2]
  exact (cuffL_fermiChart i hx).area_eq u v

/-! ## Positivity and density -/

private theorem surjective {f : B → Pants} {x} (h : FermiChart f x) :
    Function.Surjective (diff f x) := by
  obtain ⟨k,hk⟩ := h.la
  have hf := hk.smoothAt
  have hx := hk.left.self_of_nhds
  change k (f x) = x at hx
  have hid : diff (f ∘ k) (f x) = diff id (f x) := diff_congr hk.right
  rw [diff_comp _ (hk.inv_smoothAt.of_le le_top), hx, diff_id] at hid
  · exact fun u => ⟨diff k (f x) u, DFunLike.congr_fun hid u⟩
  · rw [hx]; exact hf.of_le le_top

private theorem isGram (y : Pants) : IsGram (metric y) := by
  obtain ⟨f,x,rfl,hf⟩ := exists_fermiChart y
  have h := hf.self_of_nhds
  constructor
  · intro u v
    obtain ⟨u,rfl⟩ := surjective h u
    obtain ⟨v,rfl⟩ := surjective h v
    rw [h.metric_eq, h.metric_eq]
    ring
  · intro u hu
    obtain ⟨u,rfl⟩ := surjective h u
    rw [h.metric_eq, ← pow_two, ← pow_two u.2]
    have : 0 < x.1 ^ 2 + C ^ 2 := by have := C_pos; positivity
    by_cases h₁ : u.1 = 0
    · have h₂ : u.2 ≠ 0 := by
        intro h₂
        apply hu
        rw [show u = 0 from Prod.ext h₁ h₂, map_zero]
      exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

public theorem metric_good : Riemannian.SmoothMetric ⊤ metric :=
  fun y => ⟨metric_vsm y, Eventually.of_forall isGram⟩

public theorem den_area (y e) : metric.density 2 y e =
    |area y (fun i => e (Pi.single i 1))| := by
  obtain ⟨f,x,rfl,hf⟩ := exists_fermiChart y
  have h := hf.self_of_nhds
  obtain ⟨u,hu⟩ := surjective h (Density.col e 0)
  obtain ⟨v,hv⟩ := surjective h (Density.col e 1)
  have he : (fun i => e (Pi.single i 1)) = ![diff f x u, diff f x v] := by
    rw [hu, hv]
    funext i
    fin_cases i <;> rfl
  rw [he, h.area_eq, ← Real.sqrt_sq_eq_abs, Riemannian.density, Gram.density, Matrix.det_fin_two]
  simp only [Gram.gramMatrix, Matrix.of_apply, ← hu, ← hv, h.metric_eq]
  congr 1
  have : 0 < x.1 ^ 2 + C ^ 2 := by have := C_pos; positivity
  generalize x.1 ^ 2 + C ^ 2 = r at *
  field_simp
  ring

end Yamabe.Surgery.Pants.MetricGeometry

end

end OAI
