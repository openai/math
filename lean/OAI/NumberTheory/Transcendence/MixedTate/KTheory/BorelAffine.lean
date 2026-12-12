module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.SimplexStokes

/-! # Integration on simplices

A variant for affine simplices in a vector space, specified by a tuple of
vertices, taking as input any function of a point and tuple of tangent vectors.
In our application such functions are defined via left-invariant tensors and
via determinants, and are well-behaved on an open cone.

Also Whitney interpolation `Whitney.Data` from partitions of unity and
an acyclic comparison argument on homogeneous cochains.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel.Affine

open Betti MeasureTheory Set
open scoped ContDiff

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ}

def edge (v : Fin (n+1) → E) (i : Fin n) : E := v i.succ - v i.castSucc

/-- Parametrization of a simplex. -/
def param (v : Fin (n+1) → E) (t : Fin n → ℝ) : E :=
  ∑ i, bary t i • v i

variable (v : Fin (n+1) → E)

def tangent : (Fin n → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (edge v i)

lemma tangent_apply (t) : tangent v t = ∑ i, t i • edge v i := by
  simp [tangent]

lemma tangent_basis (i : Fin n) : tangent v (timeVector i) = edge v i := by
  simp [tangent_apply, timeVector_apply]

lemma param_vertex (i : Fin (n+1)) :
    param v (times (vertex i)) = v i := by
  simp [param, vertex]

lemma param_eq (t) : param v t = tangent v t + v 0 := by
  rw [param, tangent_apply]
  simp only [bary, Pi.sub_apply, sub_smul, edge, smul_sub, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i => lo t i • v i)]
  simp only [hi_zero, hi_succ, lo_cast, lo_last, one_smul, zero_smul, add_zero]
  abel

lemma contDiff_param : ContDiff ℝ ∞ (param v) := by
  rw [show param v = _ from funext (param_eq v)]
  fun_prop

lemma fderiv_param (t) : fderiv ℝ (param v) t = tangent v := by
  rw [show param v = _ from funext (param_eq v)]
  simp

lemma param_map_add (L : E →ₗ[ℝ] F) (b : F) (t) :
    param (fun i => L (v i) + b) t = L (param v t) + b := by
  simp only [param, smul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, sum_bary, one_smul, map_sum]
  simp

lemma param_face {j : Fin (n+2)} (w : Fin (n+2) → E) :
    param w ∘ faceTM j = param (w ∘ j.succAbove) := by
  funext t
  rw [Function.comp_apply, param_eq]
  refine (param_map_add (fun i => times (vertex (j.succAbove i)))
    (tangent w).toLinearMap (w 0) t).symm.trans ?_
  refine congrArg (param · t) (funext fun i => ?_)
  exact (param_eq w _).symm.trans (param_vertex w _)

/-- The simplex, as a compact set. -/
def region := param v '' ordered n

lemma isCompact_region : IsCompact (region v) :=
  (isCompact_ordered n).image (contDiff_param v).continuous

lemma region_subset_convex {s : Set E} (hs : Convex ℝ s) (hv : ∀ i, v i ∈ s) :
    region v ⊆ s := by
  rintro _ ⟨t,ht,rfl⟩
  exact hs.sum_mem (fun i _ => (ordered_bary ht).1 i) (sum_bary t) (fun i _ => hv i)

lemma region_face (w : Fin (n+2) → E) (j : Fin (n+2)) :
    region (w ∘ j.succAbove) ⊆ region w := by
  rw [region, ← param_face]
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨faceTM j t, faceTM_mem j ht,rfl⟩

/-- Integrate a function on a simplex; the function expects positions and tangents. -/
def int (v : Fin (n+1) → E) (f : E → (Fin n → E) → ℂ) : ℂ :=
  ∫ t in ordered n, f (param v t) (edge v)

lemma int_congr {f g : E → (Fin n → E) → ℂ}
    (h : ∀ x ∈ region v, ∀ z, f x z = g x z) :
    int v f = int v g :=
  setIntegral_congr_fun (measurableSet_ordered n) fun t ht => h _ ⟨t,ht,rfl⟩ _

lemma int_map_add (L : E →ₗ[ℝ] F) (b : F) (f : F → (Fin n → F) → ℂ) :
    int (fun i => L (v i) + b) f =
      int v (fun x z => f (L x + b) (fun i => L (z i))) := by
  have h : edge (fun i => L (v i) + b) = fun i => L (edge v i) := by
    ext i
    simp [edge]
  simp only [int, param_map_add, h]

lemma int_map (L : E →ₗ[ℝ] F) (f : F → (Fin n → F) → ℂ) :
    int (fun i => L (v i)) f = int v (fun x z => f (L x) (fun i => L (z i))) := by
  simpa only [add_zero] using int_map_add v L 0 f

lemma int_zero : int v (fun _ _ => 0) = 0 := integral_zero _ _

lemma int_const_mul (c : ℂ) (f : E → (Fin n → E) → ℂ) :
    int v (fun x z => c * f x z) = c * int v f :=
  integral_const_mul c _

lemma int_dim_zero (w : Fin 1 → E) (f : E → (Fin 0 → E) → ℂ) :
    int w f = f (w 0) (edge w) := by
  rw [int, integral_ordered_zero, param_eq, map_zero, zero_add]

variable {f g : E → (Fin n → E) → ℂ}

lemma int_integrable (hf : ∀ z, ContinuousOn (fun x => f x z) (region v)) :
    IntegrableOn (fun t => f (param v t) (edge v)) (ordered n) :=
  ((hf _).comp (contDiff_param v).continuous.continuousOn (mapsTo_image _ _))
    |>.integrableOn_compact (isCompact_ordered n)

lemma int_add (hf : ∀ z, ContinuousOn (fun x => f x z) (region v))
    (hg : ∀ z, ContinuousOn (fun x => g x z) (region v)) :
    int v (fun x z => f x z + g x z) = int v f + int v g :=
  integral_add (int_integrable v hf) (int_integrable v hg)

lemma int_sub (hf : ∀ z, ContinuousOn (fun x => f x z) (region v))
    (hg : ∀ z, ContinuousOn (fun x => g x z) (region v)) :
    int v (fun x z => f x z - g x z) = int v f - int v g :=
  integral_sub (int_integrable v hf) (int_integrable v hg)

lemma int_sum {ι : Type*} {a : ι → E → (Fin n → E) → ℂ} (s : Finset ι)
    (ha : ∀ i ∈ s, ∀ z, ContinuousOn (fun x => a i x z) (region v)) :
    int v (fun x z => ∑ i ∈ s, a i x z) = ∑ i ∈ s, int v (a i) :=
  integral_finsetSum _ fun i hi => int_integrable v (ha i hi)

lemma continuous_int {P : Type*} [TopologicalSpace P] {a : P → E → (Fin n → E) → ℂ}
    (ha : ∀ z, Continuous (fun p : P × region v => a p.1 p.2 z)) :
    Continuous (fun p => int v (a p)) := by
  let : CompactSpace (region v) := isCompact_iff_compactSpace.mp (isCompact_region v)
  let A : C(P, C(region v, ℂ)) := ContinuousMap.curry ⟨_, ha (edge v)⟩
  have h p z : ContinuousOn (fun x => a p x z) (region v) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((ha z).comp (continuous_const.prodMk continuous_id'))
  refine continuous_iff_continuousAt.mpr fun p => tendsto_iff_dist_tendsto_zero.mpr ?_
  have ht : Filter.Tendsto (fun q => dist (A q) (A p) * volume.real (ordered n))
      (nhds p) (nhds 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp (A.continuous.tendsto p)).mul_const
      (volume.real (ordered n))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) fun q => ?_
  rw [dist_eq_norm, ← int_sub v (h q) (h p), dist_eq_norm]
  exact norm_setIntegral_le_of_norm_le_const (isCompact_ordered n).measure_lt_top
    fun t ht => (A q - A p).norm_coe_le_norm ⟨_,t,ht,rfl⟩

/-! ## Stokes on affine simplices -/

open Analytic

variable [FiniteDimensional ℝ E]

lemma int_eval (a : E → Ext E) :
    int v (fun x z => Ext.eval z (a x)) =
      orderedIntegral (Ext.pullback (param v) a) := by
  simp only [int, orderedIntegral, Ext.pullback, Ext.eval_pull, fderiv_param, tangent_basis]

lemma int_d (w : Fin (n+2) → E) (a : E → Ext E)
    (ha : ∀ x ∈ region w, ContDiffAt ℝ ∞ a x) :
    int w (fun x z => Ext.eval z (Ext.d a x)) =
      ∑ j : Fin (n+2), (-1 : ℂ)^j.val *
        int (w ∘ j.succAbove) (fun x z => Ext.eval z (a x)) := by
  have hp {t} := (contDiff_param w).contDiffAt (x := t)
  have h (t) (ht : t ∈ ordered (n+1)) := ha _ ⟨t,ht,rfl⟩
  rw [int_eval,
    ← orderedIntegral_congr (fun t ht => Ext.d_pullback hp
      ((h t ht).differentiableAt (by simp))),
    orderedIntegral_d (fun t ht =>
      (Ext.contDiffAt_pullback hp (h t ht)).of_le (by simp))]
  refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  rw [int_eval, ← param_face]
  exact orderedIntegral_congr fun _ _ => (Ext.pullback_comp
    (hp.differentiableAt (by simp))
    ((contDiff_faceTM (d := 1) j).differentiable one_ne_zero _) a).symm

/-- Wedge of differentials. -/
def dwedge (p : Fin n → E → ℂ) (x : E) : Ext E :=
  Ext.wedge n (fun i => fderiv ℝ (p i) x)

lemma dwedge_succ (p : Fin (n+1) → E → ℂ) :
    dwedge p = fun x => Ext.ι (fderiv ℝ (p 0) x) * dwedge (p ∘ Fin.succ) x :=
  funext fun _ => Ext.wedge_succ _

variable {x : E}

private lemma dwedge_aux {p : Fin n → E → ℂ} (hp : ∀ i, ContDiffAt ℝ ∞ (p i) x) :
    ContDiffAt ℝ ∞ (dwedge p) x ∧ Ext.d (dwedge p) x = 0 := by
  induction n with
  | zero =>
    rw [show dwedge p = fun _ => 1 by ext; simp [dwedge]]
    exact ⟨contDiffAt_const, Ext.d_const ..⟩
  | succ n ih =>
    obtain ⟨h,e⟩ := ih (p := p ∘ Fin.succ) (fun i => hp i.succ)
    have h₀ : ContDiffAt ℝ ∞ (fun x => Ext.ι (fderiv ℝ (p 0) x)) x :=
      ContDiffAt.post_linear ((hp 0).fderiv_right (by simp)) _
    have e₀ : Ext.d (fun x => Ext.ι (fderiv ℝ (p 0) x)) x = 0 := by
      refine Eq.trans (Ext.d_congr ?_) (Ext.d_d
        (ContDiffAt.post_linear (hp 0) (Algebra.linearMap ℂ (Ext E))))
      filter_upwards [((hp 0).of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with y hy
      exact (Ext.d_algebraMap (hy.differentiableAt one_ne_zero)).symm
    rw [dwedge_succ]
    refine ⟨h₀.mul h, ?_⟩
    rw [Ext.d_mul (h₀.differentiableAt (by simp)) (h.differentiableAt (by simp)),
      e₀, e, mul_zero, zero_mul, add_zero]

def jac (p : Fin n → E → ℂ) (x : E) (z : Fin n → E) : ℂ :=
  (Matrix.of fun i j => fderiv ℝ (p i) x (z j)).det

lemma eval_dwedge (p : Fin n → E → ℂ) (x : E) (z : Fin n → E) :
    Ext.eval z (dwedge p x) = jac p x z :=
  Ext.eval_wedge ..

lemma continuousAt_jac {p : Fin n → E → ℂ}
    (hp : ∀ i, ContDiffAt ℝ ∞ (p i) x) (z : Fin n → E) :
    ContinuousAt (fun y => jac p y z) x := by
  simp only [← eval_dwedge]
  exact (ContDiffAt.post_linear (dwedge_aux hp).1 (Ext.eval z)).continuousAt

lemma d_smul_dwedge {p : Fin (n+1) → E → ℂ}
    (hp : ∀ i, ContDiffAt ℝ ∞ (p i) x) :
    Ext.d (fun y => p 0 y • dwedge (p ∘ Fin.succ) y) x = dwedge p x := by
  obtain ⟨h,e⟩ := dwedge_aux (p := p ∘ Fin.succ) (fun i => hp i.succ)
  rw [Ext.d_smul ((hp 0).differentiableAt (by simp)) (h.differentiableAt (by simp)),
    e, smul_zero, add_zero, dwedge_succ p]

/-- Stokes for the weight built out of n+1 functions. -/
lemma int_jac (w : Fin (n+2) → E) (p : Fin (n+1) → E → ℂ)
    (hp : ∀ x ∈ region w, ∀ i, ContDiffAt ℝ ∞ (p i) x) :
    int w (jac p) =
      ∑ j : Fin (n+2), (-1 : ℂ)^j.val *
        int (w ∘ j.succAbove) (fun x z => p 0 x * jac (p ∘ Fin.succ) x z) := by
  have h := int_d w (fun y => p 0 y • dwedge (p ∘ Fin.succ) y) (fun x hx =>
    (hp x hx 0).smul (dwedge_aux (fun i => hp x hx i.succ)).1)
  simp only [map_smul, smul_eq_mul, eval_dwedge] at h
  refine (int_congr w ?_).trans h
  intro x hx z
  rw [d_smul_dwedge (hp x hx), eval_dwedge]

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel.Affine

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel

/-- Complex-valued function of a tuple. -/
abbrev Co (X : Type*) (n : ℕ) := (Fin (n+1) → X) → ℂ

def cob {X : Type*} {n : ℕ} (c : Co X n) : Co X (n+1) :=
  fun v => ∑ j : Fin (n+2), (-1 : ℂ)^j.val * c (v ∘ j.succAbove)

namespace Whitney

open _root_.OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel.Affine Set
open scoped ContDiff

variable {I : Type*} {k n : ℕ}

/-- All tuples on a finite set. -/
def box (k : ℕ) (s : Finset I) : Finset (Fin k → I) :=
  Fintype.piFinset (fun _ => s)

lemma mem_box {s : Finset I} {u : Fin k → I} :
    u ∈ box k s ↔ ∀ j, u j ∈ s := Fintype.mem_piFinset

lemma card_box (s : Finset I) : (box k s).card = s.card ^ k := by
  simp [box]

lemma sum_box_slice (s : Finset I) (j : Fin (k+1)) (f : (Fin (k+1) → I) → ℂ) :
    ∑ u ∈ box _ s, f u =
      ∑ v ∈ box k s, ∑ i ∈ s, f (j.insertNth i v) := by
  rw [Finset.sum_comm, ← Finset.sum_product']
  symm
  refine Finset.sum_equiv (Fin.insertNthEquiv (fun _ => I) j)
    (fun (i,v) => ?_) (fun _ _ => rfl)
  change (_,_) ∈ _ ↔ j.insertNth i v ∈ box _ s
  rw [Finset.mem_product, mem_box, mem_box, Fin.forall_iff_succAbove j]
  simp

lemma sum_box_slice_mul (s : Finset I) (j : Fin (k+1)) (f : (Fin (k+1) → I) → ℂ)
    (g : (Fin k → I) → ℂ) :
    ∑ u ∈ box _ s, g (u ∘ j.succAbove) * f u =
      ∑ v ∈ box k s, g v * ∑ i ∈ s, f (j.insertNth i v) := by
  rw [sum_box_slice s j]
  simp only [Function.comp_def, Fin.insertNth_apply_succAbove, Finset.mul_sum]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A locally finite smooth partition (and its differentiated sum). -/
structure Data (I E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : Set E
  p : I → E → ℂ
  live : E → Set I
  smooth {x} (hx : x ∈ U) (i) : ContDiffAt ℝ ∞ (p i) x
  compact {K : Set E} (h : IsCompact K) (hK : K ⊆ U) :
    ∃ s : Finset I, ∀ x ∈ K, live x ⊆ s
  zero {x i} (hx : x ∈ U) (hi : i ∉ live x) : p i x = 0
  dzero {x i} (hx : x ∈ U) (hi : i ∉ live x) : fderiv ℝ (p i) x = 0
  sum {x} (hx : x ∈ U) {s : Finset I} (hs : live x ⊆ s) : ∑ i ∈ s, p i x = 1
  dsum {x} (hx : x ∈ U) {s : Finset I} (hs : live x ⊆ s) :
    ∑ i ∈ s, fderiv ℝ (p i) x = 0

namespace Data

variable (d : Data I E)

def weight (u : Fin (n+1) → I) (x : E) (z : Fin n → E) : ℂ :=
  d.p (u 0) x * jac (d.p ∘ u ∘ Fin.succ) x z

variable {x : E}

lemma weight_zero (u : Fin (n+1) → I) (hx : x ∈ d.U) (j) (hj : u j ∉ d.live x) (z) :
    d.weight u x z = 0 := by
  rw [weight]
  cases j using Fin.cases with
  | zero => rw [d.zero hx hj, zero_mul]
  | succ j =>
    refine mul_eq_zero_of_right _ (Matrix.det_eq_zero_of_row_eq_zero j ?_)
    simp [d.dzero hx hj]

lemma sum_zero (u : Fin n → I) (hx : x ∈ d.U) {s : Finset I}
    (hs : d.live x ⊆ s) (z) :
    ∑ i ∈ s, d.weight ((0 : Fin (n+1)).insertNth i u) x z =
      jac (d.p ∘ u) x z := by
  simp [weight, Function.comp_def, ← Finset.sum_mul, d.sum hx hs]

lemma sum_succ (u : Fin n → I) (hx : x ∈ d.U) {s : Finset I}
    (hs : d.live x ⊆ s) (j : Fin n) (z) :
    ∑ i ∈ s, d.weight (j.succ.insertNth i u) x z = 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    have h₀ (i : I) : j.succ.insertNth (α := fun _ => I) i u 0 = u 0 := by
      rw [← Fin.succ_succAbove_zero j, Fin.insertNth_apply_succAbove]
    simp only [weight, h₀, ← Finset.mul_sum]
    let g (i) (l) := fderiv ℝ (d.p i) x (z l)
    have sum_g : ∑ i ∈ s, g i = 0 := by
      ext l
      simp [g, ← sum_apply, d.dsum hx hs]
    let m : Fin (n+1) → Fin (n+1) → ℂ := j.insertNth 0 (g ∘ u ∘ Fin.succ)
    have row (i) : jac (d.p ∘ (j.succ.insertNth i u) ∘ Fin.succ) x z =
        Matrix.detRowAlternating (Function.update m j (g i)) := by
      change Matrix.detRowAlternating (g ∘ j.succ.insertNth i u ∘ Fin.succ) = _
      congr 1
      funext k
      cases k using Fin.succAboveCases j
      · simp
      · rename_i k
        rw [Function.comp_apply, Function.comp_apply, ← Fin.succ_succAbove_succ,
          Fin.insertNth_apply_succAbove]
        simp [m]
    simp only [row, ← AlternatingMap.map_update_sum, sum_g]
    simp

/-- Whitney-style interpolation from functions of tuples to differential forms.
Only the evaluation on tangent vectors is needed here. -/
def form (c : Co I n) (x : E) (z : Fin n → E) : ℂ :=
  ∑' u, c u * d.weight u x z

lemma form_sum (c : Co I n) (hx : x ∈ d.U) {s : Finset I}
    (hs : d.live x ⊆ s) (z) :
    d.form c x z = ∑ u ∈ box _ s, c u * d.weight u x z := by
  refine tsum_eq_sum fun u hu => ?_
  obtain ⟨j,hj⟩ := not_forall.mp (mem_box.not.mp hu)
  rw [d.weight_zero _ hx j (mt (@hs _) hj), mul_zero]

lemma form_cob (c : Co I n) (hx : x ∈ d.U) {s : Finset I}
    (hs : d.live x ⊆ s) (z) :
    d.form (cob c) x z = ∑ u ∈ box _ s, c u * jac (d.p ∘ u) x z := by
  rw [d.form_sum _ hx hs]
  simp only [cob, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_box_slice_mul]
  rw [Fin.sum_univ_succ]
  simp only [fun u => d.sum_zero u hx hs, fun u => d.sum_succ u hx hs]
  simp

def project (c : Co I n) : Co E n :=
  fun v => int v (d.form c)

variable [FiniteDimensional ℝ E]

lemma continuousAt_weight (u : Fin (n+1) → I) (hx : x ∈ d.U) (z) :
    ContinuousAt (fun y => d.weight u y z) x :=
  (d.smooth hx _).continuousAt.mul (continuousAt_jac (fun _ => d.smooth hx _) _)

lemma project_sum (c : Co I n) (v) (h : region v ⊆ d.U)
    {s : Finset I} (hs : ∀ y ∈ region v, d.live y ⊆ s) :
    d.project c v = ∑ u ∈ box _ s, c u * int v (d.weight u) := by
  simp only [← int_const_mul]
  rw [← int_sum]
  · exact int_congr v fun y hy z => d.form_sum _ (h hy) (hs y hy) z
  · exact fun _ _ z y hy => (continuousAt_const.mul
      (d.continuousAt_weight _ (h hy) z)).continuousWithinAt

lemma project_add (c c' : Co I n) (v) (h : region v ⊆ d.U) :
    d.project (c+c') v = d.project c v + d.project c' v := by
  obtain ⟨s,hs⟩ := d.compact (isCompact_region v) h
  simp [fun a => d.project_sum a v h hs, add_mul, Finset.sum_add_distrib]

omit [FiniteDimensional ℝ E] in
lemma project_const (c : ℂ) (v : Fin 1 → E) (hx : v 0 ∈ d.U) :
    d.project (fun _ => c) v = c := by
  obtain ⟨s,h⟩ := d.compact isCompact_singleton (singleton_subset_iff.mpr hx)
  have hs := h _ (mem_singleton _)
  rw [project, int_dim_zero, d.form_sum _ hx hs, ← Finset.mul_sum,
    sum_box_slice s (0 : Fin 1)]
  simp only [fun u => d.sum_zero u hx hs]
  simp [jac, card_box]

theorem project_cob (c : Co I n) (v) (h : region v ⊆ d.U) :
    d.project (cob c) v = cob (d.project c) v := by
  obtain ⟨s,hs⟩ := d.compact (isCompact_region v) h
  rw [project, int_congr v (g := fun x z =>
    ∑ u ∈ box _ s, c u * jac (d.p ∘ u) x z) (fun _ hx => d.form_cob _ (h hx) (hs _ hx)),
    int_sum]
  · simp only [int_const_mul,
      fun u : Fin (n+1) → I => int_jac v (d.p ∘ u) (fun _ hx _ => d.smooth (h hx) _),
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [d.project_sum _ _ ((region_face v j).trans h)
      (fun _ hx => hs _ (region_face v j hx)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · exact fun _ _ z _ hx => (continuousAt_const.mul
      (continuousAt_jac (fun _ => d.smooth (h hx) _) z)).continuousWithinAt

end Data
end Whitney

/-! ## The homogeneous cochain resolution -/

variable {X Y : Type*} {n : ℕ}

lemma cob_add (a b : Co X n) : cob (a+b) = cob a + cob b := by
  ext; simp [cob, mul_add, Finset.sum_add_distrib]

lemma cob_sub (a b : Co X n) : cob (a-b) = cob a - cob b := by
  ext; simp [cob, mul_sub, Finset.sum_sub_distrib]

lemma cob_zero : cob (0 : Co X n) = 0 := by ext; simp [cob]

def cobHom : Co X n →+ Co X (n+1) where
  toFun := cob
  map_add' := cob_add
  map_zero' := cob_zero

/-- Pullback of functions on tuples. -/
def pre (f : X → Y) : Co Y n →+ Co X n where
  toFun c v := c (f ∘ v)
  map_add' _ _ := rfl
  map_zero' := rfl

lemma cob_pre (f : X → Y) (c : Co Y n) : cob (pre f c) = pre f (cob c) := rfl

/-- Contract at a vertex. -/
def contract (x : X) : Co X (n+1) →+ Co X n where
  toFun c v := c (Fin.cons x v)
  map_add' _ _ := rfl
  map_zero' := rfl


lemma cob_const (a : ℂ) : cob (fun _ : Fin 1 → X => a) = 0 := by
  ext; simp [cob, Fin.sum_univ_succ]

lemma contract_cob_zero (x : X) (c : Co X 0) :
    contract x (cob c) = c - fun _ => c (fun _ => x) := by
  funext v
  have h (i : Fin 1) : (Fin.cons x v : Fin 2 → X) ((1 : Fin 2).succAbove i) = x := by
    rw [Subsingleton.elim i 0]; rfl
  simp [contract, cob, Fin.sum_univ_succ, Function.comp_def, h, sub_eq_add_neg]

lemma contract_cob (x : X) (c : Co X (n+1)) :
    contract x (cob c) = c - cob (contract x c) := by
  funext v
  change cob c (Fin.cons x v) = _
  rw [cob, Fin.sum_univ_succ]
  have h (j : Fin (n+2)) :
      (Fin.cons x v : Fin (n+3) → X) ∘ j.succ.succAbove =
        Fin.cons x (v ∘ j.succAbove) := by
    ext i; cases i using Fin.cases <;> simp
  simp only [h]
  simp [Function.comp_def, cob, contract, pow_succ, sub_eq_add_neg]

lemma contract_ext {a b : Co X (n+1)} (h : ∀ x, contract x a = contract x b) :
    a = b := by
  funext v
  rw [← Fin.cons_self_tail v]
  exact congrFun (h _) _

lemma cob_cob (c : Co X n) : cob (cob c) = 0 := by
  induction n with
  | zero => exact contract_ext fun _ => by rw [map_zero, contract_cob,
      contract_cob_zero, cob_sub, cob_const, sub_zero, sub_self]
  | succ n ih => exact contract_ext fun _ => by simp [contract_cob, cob_sub, ih]

variable [Mul X] [Mul Y]

abbrev translate (x : X) : Co X n →+ Co X n := pre (· * x)

def Invariant (c : Co X n) := ∀ x, translate x c = c

def Respect (f : X → Y) {m : ℕ} (r : Co Y n →+ Co X m) :=
  ∀ x c, translate x (r c) = r (translate (f x) c)

lemma Respect.sub {f : X → Y} {m : ℕ} {r s : Co Y n →+ Co X m}
    (hr : Respect f r) (hs : Respect f s) : Respect f (r-s) :=
  fun x c => by simp only [AddMonoidHom.sub_apply, map_sub, hr x, hs x]

lemma Respect.cob {f : X → Y} {m : ℕ} {r : Co Y n →+ Co X m}
    (hr : Respect f r) : Respect f (cobHom.comp r) :=
  fun x c => congrArg cobHom (hr x c)

lemma Respect.invariant {f : X → Y} {m : ℕ} {r : Co Y n →+ Co X m}
    (hr : Respect f r) {c} (hc : Invariant c) : Invariant (r c) :=
  fun x => by rw [hr x, hc _]

lemma contract_translate (x y : X) (c : Co X (n+1)) :
    contract x (translate y c) = translate y (contract (x*y) c) := by
  funext v
  refine congrArg c (funext fun i => ?_)
  cases i using Fin.cases <;> simp

namespace Co

def fill (f : X → Y) (r : Co Y n →+ Co X n) : Co Y (n+1) →+ Co X n where
  toFun c v := r (contract (f (v 0)) c) v
  map_add' _ _ := funext fun _ => by simp
  map_zero' := funext fun _ => by simp

variable (f : X → Y) (hf : ∀ x y, f (x*y) = f x * f y)

include hf in
lemma respect_fill {r : Co Y n →+ Co X n} (hr : Respect f r) :
    Respect f (fill f r) := by
  intro x c
  funext v
  change r (contract (f (v 0 * x)) c) (fun i => v i * x) =
    r (contract (f (v 0)) (translate (f x) c)) v
  rw [hf, contract_translate, ← hr x]; rfl

include hf in
lemma respect_pre : Respect f (n := n) (pre f) :=
  fun x c => funext fun v => congrArg c (funext fun i => hf (v i) x)

variable (M : ∀ k, Co Y k →+ Co X k)
  (hm : ∀ k, Respect f (M k))
  (hc : ∀ k c, M (k+1) (cob c) = cob (M k c))
include hf hm hc

private lemma lift (hz : ∀ a, M 0 (fun _ => a) = 0) (k) :
    ∃ h : Co Y (k+1) →+ Co X k, Respect f h ∧
      ∀ c, M (k+1) (cob c) = cob (h (cob c)) := by
  induction k with
  | zero =>
    refine ⟨fill f (M 0), respect_fill f hf (hm _), fun c => ?_⟩
    rw [hc]
    refine congrArg cob (funext fun v => ?_)
    change _ = M 0 (contract _ (cob c)) v
    rw [contract_cob_zero, map_sub, hz, sub_zero]
  | succ k ih =>
    obtain ⟨h,hh,e⟩ := ih
    let r := M (k+1) - cobHom.comp h
    have hr : Respect f r := (hm _).sub hh.cob
    have er (b) : r (cob b) = 0 := sub_eq_zero.mpr (e b)
    refine ⟨fill f r, respect_fill f hf hr, fun c => ?_⟩
    have he : fill f r (cob c) = r c := by
      funext v
      change r (contract _ (cob c)) v = _
      rw [contract_cob, map_sub, er, sub_zero]
    rw [he, hc]
    change _ = cob (M _ c - cob (h c))
    rw [cob_sub, cob_cob, sub_zero]

/-- Acyclic comparison for tuple cochains. Any unital, equivariant cochain
map agrees with pullback on cohomology (here in positive degrees). -/
theorem compare [Nonempty Y] (hu : ∀ a, M 0 (fun _ => a) = fun _ => a)
    (c : Co Y (n+1)) (hi : Invariant c) (hz : cob c = 0) :
    ∃ b : Co X n, Invariant b ∧ M _ c - pre f c = cob b := by
  obtain ⟨h,hh,e⟩ := lift f hf (fun k => M k - pre f)
    (fun k => (hm k).sub (respect_pre f hf))
    (by simp [hc, cob_sub, cob_pre])
    (fun a => sub_eq_zero.mpr (hu a)) n
  refine ⟨h c, hh.invariant hi, ?_⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hys := contract_cob y c
  rw [hz, map_zero] at hys
  rw [sub_eq_zero.mp hys.symm]
  exact e _

end Co
end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel
