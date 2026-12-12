module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Lift
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.GateSystem

/-!
# Splitting an open set into charts (up to lower-dimensional subsets)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology

open Geo
open scoped ContDiff

variable {n : ℕ}

/-- Signed Jacobian determinant. -/
def jac (τ : MapBox n) (x : BoxSpace n) : ℝ := (fderiv ℝ τ x).det

structure Chart (τ : MapBox n) : Prop where
  sa : SA ∅ τ
  smooth : ContDiffOn ℝ ω τ box
  ne (x) : x ∈ box → jac τ x ≠ 0
  inj : InjOn τ box

variable {τ σ : MapBox n}

lemma Chart.deriv (h : Chart τ) {x} (hx : x ∈ box) : DifferentiableAt ℝ τ x :=
  (h.smooth.contDiffAt (open_box.mem_nhds hx)).differentiableAt (by simp)

lemma Chart.open_image (h : Chart τ) : IsOpen (τ '' box) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  let e := ((fderiv ℝ τ x).toLinearMap.equivOfDetNeZero (h.ne x hx)).toContinuousLinearEquiv
  have he : HasStrictFDerivAt τ e.toContinuousLinearMap x :=
    (h.smooth.contDiffAt (open_box.mem_nhds hx)).hasStrictFDerivAt (by simp)
  rw [← he.map_nhds_eq_of_equiv]
  exact image_mem_map (open_box.mem_nhds hx)

lemma Chart.jac_comp (h : Chart τ) (g : Chart σ) (m : MapsTo σ box box)
    {x} (hx : x ∈ box) : jac (τ ∘ σ) x = jac τ (σ x) * jac σ x := by
  unfold jac
  rw [fderiv_comp _ (h.deriv (m hx)) (g.deriv hx)]
  exact LinearMap.det_comp ..

lemma Chart.comp (h : Chart τ) (g : Chart σ) (m : MapsTo σ box box) :
    Chart (τ ∘ σ) where
  sa := h.sa.comp g.sa
  smooth := h.smooth.comp g.smooth m
  ne _ hx := by rw [h.jac_comp g m hx]; exact mul_ne_zero (h.ne _ (m hx)) (g.ne _ hx)
  inj := h.inj.comp g.inj m

lemma jac_id (x : BoxSpace n) : jac id x = 1 := by simp [jac, ContinuousLinearMap.det]

lemma chart_id : Chart (id : MapBox n) :=
  ⟨SA.self, contDiffOn_id, by simp [jac_id], injOn_id _⟩

/-- The monomial changes used for subdivisions, preserving readiness. -/
structure Change (τ : MapBox n) : Prop where
  chart : Chart τ
  maps : MapsTo τ box box
  jacobian : Ready (jac τ)
  coord (i) : Ready (fun x => τ x i)

lemma Change.pull (g : Change σ) {f} (hf : Ready f) : Ready (f ∘ σ) :=
  hf.comp g.coord g.maps

lemma Change.jac_comp (g : Change σ) (h : Chart τ) (hj : Ready (jac τ)) :
    Ready (jac (τ ∘ σ)) :=
  ((g.pull hj).mul g.jacobian).congr fun _ hx => (h.jac_comp g.chart g.maps hx).symm

lemma Change.comp (h : Change τ) (g : Change σ) : Change (τ ∘ σ) :=
  ⟨h.chart.comp g.chart g.maps, h.maps.comp g.maps,
    g.jac_comp h.chart h.jacobian, fun i => g.pull (h.coord i)⟩

lemma change_id : Change (id : MapBox n) :=
  ⟨chart_id, mapsTo_id _, Ready.one.congr (fun x _ => (jac_id x).symm), Ready.coord⟩

variable {ι : Type} {s : Set (BoxSpace n)}

structure Cover (s : Set (BoxSpace n)) (t : ι → MapBox n) : Prop where
  chart (i) : Chart (t i)
  maps (i) : MapsTo (t i) box s
  sep (i j) {x y} : x ∈ box → y ∈ box → t i x = t j y → i = j
  dense : s ⊆ closure (⋃ i, t i '' box)

lemma Cover.disjoint {t : ι → MapBox n} (h : Cover s t) :
    Pairwise (Function.onFun Disjoint fun i => t i '' box) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  exact hij (h.sep i j hx hy e.symm)

lemma Cover.comp {t : ι → MapBox n} {κ : ι → Type} {r : ∀ i, κ i → MapBox n}
    (h : Cover s t) (g : ∀ i, Cover box (r i)) :
    Cover s (fun k : Sigma κ => t k.1 ∘ r k.1 k.2) where
  chart k := (h.chart _).comp ((g _).chart _) ((g _).maps _)
  maps k := (h.maps _).comp ((g _).maps _)
  sep := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ x y hx hy e
    have hx' := (g i).maps j hx
    have hy' := (g i').maps j' hy
    obtain rfl := h.sep i i' hx' hy' e
    obtain rfl := (g i).sep j j' hx hy ((h.chart i).inj hx' hy' e)
    rfl
  dense := by
    refine h.dense.trans (closure_minimal (iUnion_subset fun i => ?_) isClosed_closure)
    rintro _ ⟨x, hx, rfl⟩
    refine closure_mono ?_ (mem_closure_image ((h.chart i).deriv hx).continuousAt ((g i).dense hx))
    rw [image_iUnion]
    refine iUnion_subset fun j => ?_
    rw [← image_comp]
    exact fun _ hx => mem_iUnion.mpr ⟨⟨i, j⟩, hx⟩

/-- A finite splitting into charts, each with property P. -/
def Split (s : Set (BoxSpace n)) (P : MapBox n → Prop) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (t : ι → MapBox n), Cover s t ∧ ∀ i, P (t i)

variable {P Q : MapBox n → Prop}

lemma Cover.split {t : ι → MapBox n} [Finite ι] (h : Cover s t)
    (g : ∀ i, Split box (fun σ => P (t i ∘ σ))) : Split s P := by
  choose κ hk r hr he using g
  exact ⟨_, inferInstance, _, h.comp hr, fun k => he k.1 k.2⟩

lemma Split.bind (h : Split s P)
    (g : ∀ τ, Chart τ → MapsTo τ box s → P τ → Split box (fun σ => Q (τ ∘ σ))) :
    Split s Q := by
  obtain ⟨ι, _, t, ht, hp⟩ := h
  exact ht.split fun i => g _ (ht.chart i) (ht.maps i) (hp i)

lemma Split.mono (h : Split s P) (g : ∀ τ, Chart τ → MapsTo τ box s → P τ → Q τ) :
    Split s Q := by
  obtain ⟨ι, _, t, ht, hp⟩ := h
  exact ⟨ι, inferInstance, t, ht, fun i => g _ (ht.chart i) (ht.maps i) (hp i)⟩

lemma Split.single (h : Chart τ) (hs : τ '' box = s) (hp : P τ) : Split s P := by
  subst s
  exact ⟨Unit, inferInstance, fun _ => τ,
    ⟨fun _ => h, fun _ _ hx => ⟨_, hx, rfl⟩,
     by intros; exact Subsingleton.elim .., (subset_iUnion (fun _ => τ '' box) ()).trans subset_closure⟩,
    fun _ => hp⟩

lemma split_id (h : P id) : Split box P := Split.single chart_id (image_id _) h

def jm (τ : MapBox n) (x : BoxSpace n) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ τ x).toLinearMap

lemma jm_det (τ : MapBox n) (x) : (jm τ x).det = jac τ x :=
  LinearMap.det_toMatrix' _

lemma jm_apply {x} (h : DifferentiableAt ℝ τ x) (i j) :
    jm τ x i j = deriv (fun y => τ (Function.update x j y) i) (x j) := by
  rw [jm, LinearMap.toMatrix'_apply]
  refine Eq.symm (HasDerivAt.deriv ?_)
  have hd : HasFDerivAt τ (fderiv ℝ τ x) (Function.update x j (x j)) := by
    simpa using h.hasFDerivAt
  exact (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt _
    (hd.comp_hasDerivAt _ (hasDerivAt_update ..))

lemma jac_coordwise (f : Fin n → ℝ → ℝ) {x}
    (h : DifferentiableAt ℝ (fun x i => f i (x i)) x) :
    jac (fun x i => f i (x i)) x = ∏ i, deriv (f i) (x i) := by
  rw [← jm_det, ← Matrix.det_diagonal]
  congr 1
  ext i j
  rw [jm_apply h]
  by_cases e : i = j
  · simp [e]
  · simp [e]

lemma ram_change {k} (hk : k ≠ 0) : Change (ram k : MapBox n) := by
  have hs : ContDiff ℝ ω (ram k : MapBox n) := by unfold ram; fun_prop
  have he (x : BoxSpace n) :
      jac (ram k) x = ∏ i, (k : ℝ) * x i ^ (k-1) := by
    unfold ram
    simpa using
      jac_coordwise (fun _ y => y ^ k) (hs.differentiable (by simp) x)
  refine ⟨⟨by unfold ram; sadef, hs.contDiffOn, ?_, ?_⟩, ram_box hk, ?_, ram_ready k⟩
  · intro x hx
    rw [he]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      mul_ne_zero (by exact_mod_cast hk) (pow_ne_zero _ (box_pos hx i).ne')
  · intro x hx y hy e
    ext i
    exact (pow_left_inj₀ (box_pos hx i).le (box_pos hy i).le hk).mp (congrFun e i)
  · rw [show jac (ram k : MapBox n) = _ from funext he]
    have hc : Ready (fun _ : BoxSpace n => (k : ℝ)) := by
      simpa using (Ready.rat (n := n) k)
    exact Ready.prod fun i _ => hc.mul ((Ready.coord i).pow _)

/-- Rectilinearization in fixed dimension. -/
def Complete (n : ℕ) : Prop :=
  ∀ {ι : Type} [Finite ι] (f : ι → BoxSpace n → ℝ), (∀ i, SA ∅ (f i)) →
    Split box fun τ => Ready (jac τ) ∧ ∀ i, Ready (f i ∘ τ)

lemma complete_of_poly [SA.QE]
    (h : ∀ {ι : Type} [Finite ι] (p : ι → Poly n),
      Split box fun τ => Ready (jac τ) ∧ ∀ i, Ready (pv (p i) ∘ τ)) :
    Complete n := by
  intro ι _ f hf
  obtain ⟨s, N, hN, g⟩ := finite_poly_test hf
  apply (h (fun i : s => i.val)).bind
  rintro τ ht _ ⟨hj, hp⟩
  have hc := ram_change (n := n) hN
  exact Split.single hc.chart (ram_image hN)
    ⟨hc.jac_comp ht hj, g τ ht.open_image (fun p h => hp ⟨p, h⟩)⟩

lemma complete_zero [SA.QE] : Complete 0 := by
  apply complete_of_poly
  intro ι _ p
  refine split_id ⟨change_id.jacobian, fun i => ?_⟩
  obtain ⟨c, e⟩ := (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).symm.surjective (p i)
  change MvPolynomial.C c = _ at e
  rw [← e]
  exact (Ready.rat c).congr fun x _ => by simp [pv]

end OAI.NumberTheory.Transcendence.Rect
