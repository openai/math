module

public import OAI.Yamabe.Manifolds.Bundle.FiberMaps
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative

namespace OAI

/-!
# Smooth nonlinear vector bundle maps

API for smooth nonlinear maps between vector bundles:
locality, operations, fiber derivative.

For bundles `P : VectorBundle X E` and `Q : VectorBundle X F`, our maps are simply functions
`f : X → E → F`; smoothness is expressed relative to frames underlying
the bundles. The predicates

* `P.SmoothFiberMapWithin Q n f s x`: Cⁿ within `s` near `x`;
* `P.SmoothFiberMapAt Q n f x`: Cⁿ near `x`;
* `P.SmoothFiberMapOn Q n f s`: Cⁿ on `s`;
* `P.SmoothFiberMap Q n f`: Cⁿ globally;

test joint smoothness on the entire fiber, over the corresponding
region in the base. Statements using these predicates work for continuous
families as in Manifolds.Space.
-/

public section

open Set Filter Topology
namespace Yamabe.Manifolds.Bundle

variable {X Y : Type*} [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {n m : ℕ∞} {P : VectorBundle X E} {Q : VectorBundle X F} {R : VectorBundle X H} {s t : Set X} {x : X}
variable {f f' : X → E → F}

/-! ## Locality -/

omit [Space X] [NormedSpace ℝ E] in
private theorem tendsto_fst (y : X) (v : E) (s : Set X) :
    Tendsto Prod.fst (𝓝[Prod.fst ⁻¹' s] (y, v)) (𝓝[s] y) :=
  continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h)

theorem SmoothFiberMapWithin.of_le (h : P.SmoothFiberMapWithin Q n f s x) (hm : m ≤ n) :
    P.SmoothFiberMapWithin Q m f s x :=
  Eventually.mono h (fun _ hy v => (hy v).of_le hm)

@[simp] theorem smoothFiberMapWithin_insert : P.SmoothFiberMapWithin Q n f (insert x s) x ↔ P.SmoothFiberMapWithin Q n f s x := by
  unfold SmoothFiberMapWithin
  rw [insert_idem]

theorem SmoothFiberMapWithin.insert_self (h : P.SmoothFiberMapWithin Q n f s x) :
    P.SmoothFiberMapWithin Q n f (insert x s) x :=
  smoothFiberMapWithin_insert.mpr h

theorem SmoothFiberMapWithin.mono_of_mem_nhdsWithin (h : P.SmoothFiberMapWithin Q n f s x)
    (hs : s ∈ 𝓝[t] x) :
    P.SmoothFiberMapWithin Q n f t x := by
  have he := insert_mem_nhdsWithin_insert hs
  filter_upwards [Eventually.filter_mono (nhdsWithin_le_of_mem he) h,
    eventually_eventually_nhdsWithin.mpr (eventually_mem_set.mpr he)] with y hy hey v
  exact (hy v).mono_of_mem_nhdsWithin ((tendsto_fst y v (insert x t)) hey)

theorem SmoothFiberMapWithin.mono (h : P.SmoothFiberMapWithin Q n f s x) (ht : t ⊆ s) :
    P.SmoothFiberMapWithin Q n f t x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin ht)

theorem SmoothFiberMapWithin.congr_of_eventuallyEq_insert (h : P.SmoothFiberMapWithin Q n f s x)
    (he : f' =ᶠ[𝓝[insert x s] x] f) : P.SmoothFiberMapWithin Q n f' s x := by
  unfold SmoothFiberMapWithin at *
  filter_upwards [h, eventually_eventually_nhdsWithin.mpr he, eventually_mem_nhdsWithin]
    with y hy hey hym v
  refine (hy v).congr_of_eventuallyEq_of_mem ?_ hym
  filter_upwards [(tendsto_fst y v (insert x s)).eventually hey] with z hz
  unfold inFrames
  rw [hz]

theorem SmoothFiberMapWithin.congr_of_eventuallyEq (h : P.SmoothFiberMapWithin Q n f s x)
    (he : f' =ᶠ[𝓝[s] x] f)
    (hx : f' x = f x) : P.SmoothFiberMapWithin Q n f' s x :=
  h.congr_of_eventuallyEq_insert (mem_nhdsWithin_insert.mpr ⟨hx, he⟩)

theorem SmoothFiberMapWithin.congr (h : P.SmoothFiberMapWithin Q n f s x) (he : ∀ y ∈ s, f' y = f y)
    (hx : f' x = f x) : P.SmoothFiberMapWithin Q n f' s x :=
  h.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall he) hx

theorem SmoothFiberMapWithin.congr_of_mem (h : P.SmoothFiberMapWithin Q n f s x)
    (he : ∀ y ∈ s, f' y = f y)
    (hx : x ∈ s) : P.SmoothFiberMapWithin Q n f' s x :=
  h.congr he (he _ hx)

theorem SmoothFiberMapWithin.smoothWithin_insert (h : P.SmoothFiberMapWithin Q n f s x) (v : E) :
    SmoothWithin n (P.inFrames Q x f) (Prod.fst ⁻¹' insert x s) (x, v) :=
  Eventually.self_of_nhdsWithin h (mem_insert ..) v

theorem SmoothFiberMapWithin.smoothWithin (h : P.SmoothFiberMapWithin Q n f s x) (v : E) :
    SmoothWithin n (P.inFrames Q x f) (Prod.fst ⁻¹' s) (x, v) :=
  (h.smoothWithin_insert v).mono (preimage_mono (subset_insert ..))

@[simp] theorem smoothFiberMapWithin_univ : P.SmoothFiberMapWithin Q n f univ x ↔ P.SmoothFiberMapAt Q n f x := Iff.rfl

theorem SmoothFiberMapAt.smoothFiberMapWithin (h : P.SmoothFiberMapAt Q n f x) :
    P.SmoothFiberMapWithin Q n f s x := SmoothFiberMapWithin.mono h (subset_univ _)

theorem SmoothFiberMapWithin.smoothFiberMapAt (h : P.SmoothFiberMapWithin Q n f s x)
    (hs : s ∈ 𝓝 x) : P.SmoothFiberMapAt Q n f x :=
  h.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs)

theorem smoothFiberMapWithin_iff_smoothFiberMapAt (hs : s ∈ 𝓝 x) :
    P.SmoothFiberMapWithin Q n f s x ↔ P.SmoothFiberMapAt Q n f x :=
  ⟨(·.smoothFiberMapAt hs), SmoothFiberMapAt.smoothFiberMapWithin⟩

theorem SmoothFiberMapAt.smoothAt (h : P.SmoothFiberMapAt Q n f x) (v : E) : SmoothAt n
    (P.inFrames Q x f) (x, v) :=
  SmoothFiberMapWithin.smoothWithin h v

theorem SmoothFiberMapOn.smoothFiberMapWithin (h : P.SmoothFiberMapOn Q n f s) (hx : x ∈ s) :
    P.SmoothFiberMapWithin Q n f s x := h x hx

theorem SmoothFiberMapOn.of_le (h : P.SmoothFiberMapOn Q n f s) (hm : m ≤ n) :
    P.SmoothFiberMapOn Q m f s :=
  fun x hx => (h x hx).of_le hm

theorem SmoothFiberMapOn.mono (h : P.SmoothFiberMapOn Q n f s) (ht : t ⊆ s) :
    P.SmoothFiberMapOn Q n f t :=
  fun x hx => (h x (ht hx)).mono ht

theorem SmoothFiberMapOn.congr (h : P.SmoothFiberMapOn Q n f s) (he : ∀ x ∈ s, f' x = f x) :
    P.SmoothFiberMapOn Q n f' s :=
  fun x hx => (h x hx).congr_of_mem he hx

theorem SmoothFiberMap.smoothFiberMapAt (h : P.SmoothFiberMap Q n f) :
    P.SmoothFiberMapAt Q n f x := h _

theorem SmoothFiberMap.smoothFiberMapWithin (h : P.SmoothFiberMap Q n f) :
    P.SmoothFiberMapWithin Q n f s x := (h _).smoothFiberMapWithin

theorem SmoothFiberMap.smoothFiberMapOn (h : P.SmoothFiberMap Q n f) : P.SmoothFiberMapOn Q n f s := fun _ _ => h.smoothFiberMapWithin

@[simp] theorem smoothFiberMapOn_univ : P.SmoothFiberMapOn Q n f univ ↔ P.SmoothFiberMap Q n f :=
  ⟨fun h x => h x (mem_univ x), SmoothFiberMap.smoothFiberMapOn⟩

theorem SmoothFiberMap.of_le (h : P.SmoothFiberMap Q n f) (hm : m ≤ n) : P.SmoothFiberMap Q m f :=
  fun x => SmoothFiberMapWithin.of_le (h x) hm

/-! ## Evaluation and composition -/

theorem SmoothFiberMapWithin.apply (h : P.SmoothFiberMapWithin Q n f s x) {u : X → E}
    (hu : P.SmoothSectionWithin n u s x) :
    Q.SmoothSectionWithin n (fun y => f y (u y)) s x := by
  unfold SmoothSectionWithin at *
  have hs := (h.smoothWithin ((P.frame x x).symm (u x))).comp_of_eq (smoothWithin_id.prodMk hu) (fun _ hi => hi) rfl
  simpa only [Function.comp_def, id_eq, inFrames, ContinuousLinearEquiv.apply_symm_apply] using hs

theorem SmoothFiberMapOn.apply (h : P.SmoothFiberMapOn Q n f s) {u : X → E}
    (hu : P.SmoothSectionOn n u s) :
    Q.SmoothSectionOn n (fun y => f y (u y)) s := fun x hx => (h x hx).apply (hu x hx)

theorem SmoothFiberMap.apply (h : P.SmoothFiberMap Q n f) {u : X → E} (hu : P.SmoothSection n u) :
    Q.SmoothSection n (fun y => f y (u y)) := fun x => SmoothFiberMapWithin.apply (h x) (hu x)

theorem SmoothFiberMapWithin.comp {g : X → F → H} (hg : Q.SmoothFiberMapWithin R n g s x)
    (hf : P.SmoothFiberMapWithin Q n f s x) :
    P.SmoothFiberMapWithin R n (fun y v => g y (f y v)) s x := by
  unfold SmoothFiberMapWithin at *
  filter_upwards [hf, hg] with y hy hy' v
  have hs := (hy' (P.inFrames Q x f (y, v))).comp_of_eq (smoothWithin_fst.prodMk (hy v)) (fun _ hi => hi) rfl
  simpa only [Function.comp_def, inFrames, ContinuousLinearEquiv.apply_symm_apply] using! hs

theorem SmoothFiberMapOn.comp {g : X → F → H} (hg : Q.SmoothFiberMapOn R n g s)
    (hf : P.SmoothFiberMapOn Q n f s) :
    P.SmoothFiberMapOn R n (fun y v => g y (f y v)) s := fun x hx => (hg x hx).comp (hf x hx)

theorem SmoothFiberMap.comp {g : X → F → H} (hg : Q.SmoothFiberMap R n g)
    (hf : P.SmoothFiberMap Q n f) :
    P.SmoothFiberMap R n (fun y v => g y (f y v)) := fun x => SmoothFiberMapWithin.comp (hg x) (hf x)

/-! ## Pullback -/

theorem SmoothFiberMapWithin.pull {u : Y → X} {t : Set Y} {y : Y}
    (h : P.SmoothFiberMapWithin Q n f s (u y))
    (hu : SmoothWithin n u t y) (hm : MapsTo u t s) :
    (P.pull u).SmoothFiberMapWithin (Q.pull u) n (f ∘ u) t y := by
  have hm' : MapsTo u (insert y t) (insert (u y) s) := hm.insert y
  have hl := hu.insert_self.continuousWithinAt.tendsto_nhdsWithin hm'
  unfold SmoothFiberMapWithin at *
  filter_upwards [hl.eventually h, hu.insert_self.eventually] with z hz huz v
  have hw : SmoothWithin n (u ∘ Prod.fst) (Prod.fst ⁻¹' insert y t) (z, v) :=
    huz.comp_of_eq smoothWithin_fst (fun _ hi => hi) rfl
  exact (hz v).comp_of_eq (hw.prodMk smoothWithin_snd)
    (fun _ hi => hm' hi) rfl

theorem SmoothFiberMapOn.pull {u : Y → X} {t : Set Y} (h : P.SmoothFiberMapOn Q n f s)
    (hu : SmoothOn n u t) (hm : MapsTo u t s) :
    (P.pull u).SmoothFiberMapOn (Q.pull u) n (f ∘ u) t :=
  fun y hy => (h (u y) (hm hy)).pull (hu y hy) hm

theorem SmoothFiberMap.pull {u : Y → X} (h : P.SmoothFiberMap Q n f) (hu : Smooth n u) :
    (P.pull u).SmoothFiberMap (Q.pull u) n (f ∘ u) :=
  fun y => SmoothFiberMapWithin.pull (h (u y)) (hu y) (mapsTo_univ ..)

/-! ## Operations -/

theorem smoothFiberMapWithin_of_inFrames_const {g : E → F} (hg : Smooth n g)
    (he : ∀ y v, f y (P.frame x y v) = Q.frame x y (g v)) : P.SmoothFiberMapWithin Q n f s x := by
  have hf : P.inFrames Q x f = g ∘ Prod.snd := by
    funext p
    rw [inFrames, he, ContinuousLinearEquiv.symm_apply_apply]; rfl
  unfold SmoothFiberMapWithin
  rw [hf]
  exact Eventually.of_forall fun y v =>
    hg.smoothWithin.comp smoothWithin_snd (mapsTo_univ ..)

theorem smoothFiberMapWithin_const_equivariant {G : Type*} (B : Bundle X G)
    (ρ : G → (E ≃L[ℝ] E)) (σ : G → (F ≃L[ℝ] F)) {f : E → F}
    (hf : Smooth n f) (he : ∀ g v, f (ρ g v) = σ g (f v)) :
    (B.push ρ).SmoothFiberMapWithin (B.push σ) n (fun _ => f) s x :=
  smoothFiberMapWithin_of_inFrames_const hf (fun y => he (B.frame x y))

@[jet] theorem smoothFiberMapWithin_id : P.SmoothFiberMapWithin P n (fun _ v => v) s x :=
  smoothFiberMapWithin_of_inFrames_const smooth_id (fun _ _ => rfl)

@[jet] theorem smoothFiberMapWithin_zero : P.SmoothFiberMapWithin Q n (fun _ _ => 0) s x :=
  smoothFiberMapWithin_of_inFrames_const (g := fun _ => 0) smooth_const (fun _ _ => (map_zero _).symm)

theorem SmoothSectionWithin.smoothFiberMapWithin_const {u : X → F}
    (hu : Q.SmoothSectionWithin n u s x) :
    P.SmoothFiberMapWithin Q n (fun y _ => u y) s x := by
  unfold SmoothSectionWithin at hu
  exact Eventually.mono hu.insert_self.eventually
    fun z hy v => hy.comp_of_eq (x := (z, v)) smoothWithin_fst (fun _ hi => hi) rfl

theorem smoothFiberMapWithin_fst : (P.sum Q).SmoothFiberMapWithin P n (fun _ => Prod.fst) s x :=
  smoothFiberMapWithin_of_inFrames_const smooth_fst (fun _ _ => rfl)

theorem smoothFiberMapWithin_snd : (P.sum Q).SmoothFiberMapWithin Q n (fun _ => Prod.snd) s x :=
  smoothFiberMapWithin_of_inFrames_const smooth_snd (fun _ _ => rfl)

theorem SmoothFiberMapWithin.fst {g : X → E → F × H} (h : P.SmoothFiberMapWithin (Q.sum R) n g s x) :
    P.SmoothFiberMapWithin Q n (fun y v => (g y v).1) s x :=
  smoothFiberMapWithin_fst.comp h

theorem SmoothFiberMapWithin.snd {g : X → E → F × H} (h : P.SmoothFiberMapWithin (Q.sum R) n g s x) :
    P.SmoothFiberMapWithin R n (fun y v => (g y v).2) s x :=
  smoothFiberMapWithin_snd.comp h

@[jet] theorem SmoothFiberMapWithin.prodMk {g : X → E → H} (hf : P.SmoothFiberMapWithin Q n f s x) (hg : P.SmoothFiberMapWithin R n g s x) :
    P.SmoothFiberMapWithin (Q.sum R) n (fun y v => (f y v, g y v)) s x := by
  unfold SmoothFiberMapWithin at *
  filter_upwards [hf, hg] with _ hy hy' v using (hy v).prodMk (hy' v)

@[jet] theorem SmoothFiberMapWithin.add (hf : P.SmoothFiberMapWithin Q n f s x) (hg : P.SmoothFiberMapWithin Q n f' s x) :
    P.SmoothFiberMapWithin Q n (fun y v => f y v + f' y v) s x := by
  have hh : (Q.sum Q).SmoothFiberMapWithin Q n (fun _ p => p.1 + p.2) s x :=
    smoothFiberMapWithin_of_inFrames_const (g := fun p => p.1 + p.2)
      (Smooth.of_contDiff (contDiff_fst.add contDiff_snd)) (fun y v => (map_add (Q.frame x y) v.1 v.2).symm)
  exact hh.comp (hf.prodMk hg)

@[jet] theorem SmoothFiberMapWithin.neg (hf : P.SmoothFiberMapWithin Q n f s x) : P.SmoothFiberMapWithin Q n (fun y v => -f y v) s x := by
  have hh : Q.SmoothFiberMapWithin Q n (fun _ w => -w) s x :=
    smoothFiberMapWithin_of_inFrames_const (g := fun w => -w)
      (Smooth.of_contDiff contDiff_id.neg) (fun _ _ => (map_neg ..).symm)
  exact hh.comp hf

@[jet] theorem SmoothFiberMapWithin.sub (hf : P.SmoothFiberMapWithin Q n f s x) (hg : P.SmoothFiberMapWithin Q n f' s x) :
    P.SmoothFiberMapWithin Q n (fun y v => f y v - f' y v) s x := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

@[jet] theorem SmoothFiberMapWithin.smul {a : X → E → ℝ} (ha : P.SmoothFiberMapWithin 1 n a s x) (hf : P.SmoothFiberMapWithin Q n f s x) :
    P.SmoothFiberMapWithin Q n (fun y v => a y v • f y v) s x := by
  have hh : ((1 : VectorBundle X ℝ).sum Q).SmoothFiberMapWithin Q n (fun _ p => p.1 • p.2) s x :=
    smoothFiberMapWithin_of_inFrames_const (g := fun p => p.1 • p.2)
      (Smooth.of_contDiff (contDiff_fst.smul contDiff_snd)) (fun y v => (map_smul (Q.frame x y) v.1 v.2).symm)
  exact hh.comp (ha.prodMk hf)

@[jet high] theorem SmoothFiberMapWithin.smul_left {a : X → ℝ} (hf : P.SmoothFiberMapWithin Q n f s x) (ha : SmoothWithin n a s x) :
    P.SmoothFiberMapWithin Q n (fun y v => a y • f y v) s x := by
  have ha' : (1 : VectorBundle X ℝ).SmoothSectionWithin n a s x := ha
  exact ha'.smoothFiberMapWithin_const.smul hf

theorem SmoothFiberMapWithin.clm_apply {g : X → E → F →L[ℝ] H}
    (hg : P.SmoothFiberMapWithin (Q.hom R) n g s x)
    (hf : P.SmoothFiberMapWithin Q n f s x) : P.SmoothFiberMapWithin R n (fun y v => g y v (f y v)) s x := by
  have hh : ((Q.hom R).sum Q).SmoothFiberMapWithin R n (fun _ p => p.1 p.2) s x := by
    apply smoothFiberMapWithin_of_inFrames_const (g := fun p => p.1 p.2)
      (Smooth.of_contDiff (contDiff_fst.clm_apply contDiff_snd))
    intro y v
    change R.frame x y (v.1 ((Q.frame x y).symm (Q.frame x y v.2))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  exact hh.comp (hg.prodMk hf)

theorem SmoothSectionWithin.nl {g : X → E →L[ℝ] F} (h : (P.hom Q).SmoothSectionWithin n g s x) :
    P.SmoothFiberMapWithin Q n (fun y v => g y v) s x :=
  h.smoothFiberMapWithin_const.clm_apply smoothFiberMapWithin_id

theorem SmoothFiberMapWithin.fiber_smooth (h : P.SmoothFiberMapWithin Q n f s x) : Smooth n
    (f x) := by
  have hk : Smooth n (fun v => P.inFrames Q x f (x, v)) := fun v =>
    (h.smoothWithin_insert v).comp (smoothWithin_const.prodMk smoothWithin_id) (fun _ _ => mem_insert ..)
  have hp : Smooth n (P.frame x x).symm := Smooth.of_contDiff (P.frame x x).symm.contDiff
  have hq : Smooth n (Q.frame x x) := Smooth.of_contDiff (Q.frame x x).contDiff
  simpa only [Function.comp_def, inFrames, ContinuousLinearEquiv.apply_symm_apply] using
    hq.comp (hk.comp hp)

/-! ## Fiber derivative -/

omit [TopologicalSpace X] [Space X] in
theorem inFrames_fderiv (x : X) :
    P.inFrames (P.hom Q) x (fun y => fderiv ℝ (f y)) =
      fun p => fderiv ℝ (fun v => P.inFrames Q x f (p.1, v)) p.2 := by
  funext p
  change _ = fderiv ℝ ((Q.frame x p.1).symm ∘ (f p.1 ∘ P.frame x p.1)) p.2
  rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
  rfl

/-- Fiber derivative preserves regularity up to losing one order.
Even on an arbitrary set in an arbitrary `Space`, we can differentiate
along the fibers. -/
theorem SmoothFiberMapWithin.fiberDeriv (h : P.SmoothFiberMapWithin Q n f s x) (hm : m + 1 ≤ n) :
    P.SmoothFiberMapWithin (P.hom Q) m (fun y => fderiv ℝ (f y)) s x := by
  unfold SmoothFiberMapWithin at *
  rw [inFrames_fderiv]
  have he : ∀ z ∈ insert x s, Prod.mk z ⁻¹' Prod.fst ⁻¹' insert x s = (univ : Set E) :=
    fun _ hz => eq_univ_of_forall (fun _ => hz)
  have hu : ∀ z, UniqueDiffOn ℝ (Prod.mk z ⁻¹' Prod.fst ⁻¹' insert x s : Set E) := by
    intro z v hv
    rw [he z hv]
    exact uniqueDiffWithinAt_univ
  filter_upwards [h, eventually_mem_nhdsWithin] with y hy hym v
  refine ((hy v).fderivWithin_right hm hu hym).congr_of_mem ?_ hym
  intro p hp
  rw [he p.1 hp, fderivWithin_univ]

theorem SmoothFiberMapWithin.fiberDeriv_apply (h : P.SmoothFiberMapWithin Q n f s x)
    (hm : m + 1 ≤ n) :
    (P.sum P).SmoothFiberMapWithin Q m (fun y p => fderiv ℝ (f y) p.1 p.2) s x :=
  ((h.fiberDeriv hm).comp smoothFiberMapWithin_fst).clm_apply smoothFiberMapWithin_snd

theorem SmoothFiberMapOn.fiberDeriv (h : P.SmoothFiberMapOn Q n f s) (hm : m + 1 ≤ n) :
    P.SmoothFiberMapOn (P.hom Q) m (fun y => fderiv ℝ (f y)) s :=
  fun x hx => (h x hx).fiberDeriv hm

theorem SmoothFiberMapOn.fiberDeriv_apply (h : P.SmoothFiberMapOn Q n f s) (hm : m + 1 ≤ n) :
    (P.sum P).SmoothFiberMapOn Q m (fun y p => fderiv ℝ (f y) p.1 p.2) s :=
  fun x hx => (h x hx).fiberDeriv_apply hm

theorem SmoothFiberMap.fiberDeriv (h : P.SmoothFiberMap Q n f) (hm : m + 1 ≤ n) :
    P.SmoothFiberMap (P.hom Q) m (fun y => fderiv ℝ (f y)) :=
  fun x => SmoothFiberMapWithin.fiberDeriv (h x) hm

theorem SmoothFiberMap.fiberDeriv_apply (h : P.SmoothFiberMap Q n f) (hm : m + 1 ≤ n) :
    (P.sum P).SmoothFiberMap Q m (fun y p => fderiv ℝ (f y) p.1 p.2) :=
  fun x => SmoothFiberMapWithin.fiberDeriv_apply (h x) hm

/-! ## Frames -/

variable {P' : VectorBundle X E} {Q' : VectorBundle X F}

theorem SmoothBundleMapWithin.nl {g : X → (E ≃L[ℝ] E)} (h : P.SmoothBundleMapWithin P' n g s x) :
    P.SmoothFiberMapWithin P' n (fun y v => g y v) s x := by
  suffices hV : (P.hom P').SmoothSectionWithin n (fun y => (g y).toContinuousLinearMap) s x from hV.nl
  unfold SmoothBundleMapWithin at h
  exact ((smoothWithin_induced_iff isEmbedding_clePair.isInducing).mp h).fst

theorem SmoothBundleMapWithin.nl_symm {g : X → (E ≃L[ℝ] E)} (h : P.SmoothBundleMapWithin P' n g s x) :
    P'.SmoothFiberMapWithin P n (fun y v => (g y).symm v) s x := by
  suffices hV : (P'.hom P).SmoothSectionWithin n (fun y => (g y).symm.toContinuousLinearMap) s x from hV.nl
  unfold SmoothBundleMapWithin at h
  exact ((smoothWithin_induced_iff isEmbedding_clePair.isInducing).mp h).snd

theorem SmoothFiberMapWithin.transport (h : P.SmoothFiberMapWithin Q n f s x)
    {a : X → (E ≃L[ℝ] E)} {b : X → (F ≃L[ℝ] F)}
    (ha : P.SmoothBundleMapWithin P' n a s x) (hb : Q.SmoothBundleMapWithin Q' n b s x) :
    P'.SmoothFiberMapWithin Q' n (fun y v => b y (f y ((a y).symm v))) s x :=
  hb.nl.comp (h.comp ha.nl_symm)

private theorem smoothFrameWithin_to_smoothBundleMapWithin_nl {g : X → (E ≃L[ℝ] E)}
    (h : P.SmoothFrameWithin n g s x) :
    (1 : VectorBundle X E).SmoothBundleMapWithin P n g s x := by
  simpa only [SmoothFrameWithin, SmoothBundleMapWithin, frame_one, mul_one] using h

theorem smoothFiberMapWithin_frame_iff {a : X → (E ≃L[ℝ] E)} {b : X → (F ≃L[ℝ] F)}
    (ha : P.SmoothFrameWithin n a s x) (hb : Q.SmoothFrameWithin n b s x) :
    P.SmoothFiberMapWithin Q n f s x ↔
      (1 : VectorBundle X E).SmoothFiberMapWithin 1 n (fun y v => (b y).symm (f y (a y v))) s x := by
  have ha' := smoothFrameWithin_to_smoothBundleMapWithin_nl ha
  have hb' := smoothFrameWithin_to_smoothBundleMapWithin_nl hb
  refine ⟨fun h => hb'.nl_symm.comp (h.comp ha'.nl), fun h => ?_⟩
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h.transport ha' hb'

theorem SmoothFiberMapWithin.inFrames_smoothFiberMapWithin (h : P.SmoothFiberMapWithin Q n f s x) :
    (1 : VectorBundle X E).SmoothFiberMapWithin 1 n (fun y v => P.inFrames Q x f (y, v)) s x := h

theorem SmoothFiberMapWithin.eventually (h : P.SmoothFiberMapWithin Q n f s x)
    (hP : P.RegularWithin n s x) (hQ : Q.RegularWithin n s x) :
    ∀ᶠ y in 𝓝[s] x, P.SmoothFiberMapWithin Q n f s y := by
  unfold SmoothFiberMapWithin at h
  filter_upwards [hP.2, hQ.2, eventually_mem_nhdsWithin,
    (eventually_eventually_nhdsWithin.mpr h).filter_mono
      (nhdsWithin_mono _ (subset_insert x s))] with y hyP hyQ hym hy
  suffices P.SmoothFiberMapWithin Q n f (insert x s) y from this.mono (subset_insert ..)
  rw [smoothFiberMapWithin_frame_iff hyP.2 hyQ.2, SmoothFiberMapWithin, insert_eq_of_mem (show y ∈ insert x s from Or.inr hym)]
  exact hy

theorem SmoothFiberMapAt.eventually (h : P.SmoothFiberMapAt Q n f x) (hP : P.RegularAt n x)
    (hQ : Q.RegularAt n x) :
    ∀ᶠ y in 𝓝 x, P.SmoothFiberMapAt Q n f y := by
  simpa only [nhdsWithin_univ, smoothFiberMapWithin_univ] using SmoothFiberMapWithin.eventually h hP hQ

theorem smoothFiberMapOn_one_iff : (1 : VectorBundle X E).SmoothFiberMapOn 1 n f s ↔
    SmoothOn n (Function.uncurry f) (Prod.fst ⁻¹' s) := by
  constructor
  · intro h p hp
    exact (h _ hp).smoothWithin p.2
  · intro h z hz
    rw [SmoothFiberMapWithin, insert_eq_of_mem hz]
    exact eventually_nhdsWithin_of_forall (fun y hy v => h (y, v) hy)

theorem smoothFiberMap_one_iff : (1 : VectorBundle X E).SmoothFiberMap 1 n f ↔ Smooth n
    (Function.uncurry f) := by
  rw [← smoothFiberMapOn_univ, smoothFiberMapOn_one_iff, preimage_univ, smoothOn_univ]

end Yamabe.Manifolds.Bundle

end

end OAI
