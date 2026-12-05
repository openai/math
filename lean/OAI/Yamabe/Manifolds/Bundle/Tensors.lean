module

public import OAI.Yamabe.Manifolds.Bundle.VectorSections

namespace OAI

public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {X : Type*} [TopologicalSpace X] [Space X]
variable {n : ℕ∞} {s : Set X} {x : X}

namespace Bundle

variable {P : VectorBundle X E} {Q : VectorBundle X F} {R : VectorBundle X G} {S : VectorBundle X H}

/-! ## Bundles and frames -/

private def homρ (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E ≃L[ℝ] E) × (F ≃L[ℝ] F) →G ((E →L[ℝ] F) ≃L[ℝ] E →L[ℝ] F) where
  toFun p := p.1.arrowCongr p.2
  map_one' := rfl
  map_mul' _ _ := rfl
  smooth' := smooth_fst.arrowCongr smooth_snd

private def sumρ (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E ≃L[ℝ] E) × (F ≃L[ℝ] F) →G ((E × F) ≃L[ℝ] E × F) where
  toFun p := p.1.prodCongr p.2
  map_one' := rfl
  map_mul' _ _ := rfl
  smooth' := smooth_fst.prodCongr smooth_snd

theorem RegularWithin.hom (hP : P.RegularWithin n s x) (hQ : Q.RegularWithin n s x) :
    (P.hom Q).RegularWithin n s x :=
  (hP.prod hQ).push (homρ E F)

theorem RegularAt.hom (hP : P.RegularAt n x) (hQ : Q.RegularAt n x) :
    (P.hom Q).RegularAt n x := RegularWithin.hom hP hQ

theorem RegularOn.hom (hP : P.RegularOn n s) (hQ : Q.RegularOn n s) :
    (P.hom Q).RegularOn n s := fun x hx => RegularWithin.hom (hP x hx) (hQ x hx)

theorem Regular.hom (hP : P.Regular n) (hQ : Q.Regular n) :
    (P.hom Q).Regular n := fun x => RegularWithin.hom (hP x) (hQ x)

theorem SmoothFrameWithin.arrowCongr {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothFrameWithin n f s x) (hg : Q.SmoothFrameWithin n g s x) :
    (P.hom Q).SmoothFrameWithin n (fun y => (f y).arrowCongr (g y)) s x :=
  (hf.prod hg).push (homρ E F)

theorem SmoothFrameAt.arrowCongr {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothFrameAt n f x) (hg : Q.SmoothFrameAt n g x) :
    (P.hom Q).SmoothFrameAt n (fun y => (f y).arrowCongr (g y)) x := SmoothFrameWithin.arrowCongr hf hg

theorem SmoothFrameOn.arrowCongr {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothFrameOn n f s) (hg : Q.SmoothFrameOn n g s) :
    (P.hom Q).SmoothFrameOn n (fun y => (f y).arrowCongr (g y)) s := fun x hx => SmoothFrameWithin.arrowCongr (hf x hx) (hg x hx)

theorem SmoothFrame.arrowCongr {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothFrame n f) (hg : Q.SmoothFrame n g) :
    (P.hom Q).SmoothFrame n (fun y => (f y).arrowCongr (g y)) := fun x => SmoothFrameWithin.arrowCongr (hf x) (hg x)

theorem RegularWithin.sum (hP : P.RegularWithin n s x) (hQ : Q.RegularWithin n s x) :
    (P.sum Q).RegularWithin n s x :=
  (hP.prod hQ).push (sumρ E F)

theorem RegularAt.sum (hP : P.RegularAt n x) (hQ : Q.RegularAt n x) :
    (P.sum Q).RegularAt n x := RegularWithin.sum hP hQ

theorem RegularOn.sum (hP : P.RegularOn n s) (hQ : Q.RegularOn n s) :
    (P.sum Q).RegularOn n s := fun x hx => RegularWithin.sum (hP x hx) (hQ x hx)

theorem Regular.sum (hP : P.Regular n) (hQ : Q.Regular n) :
    (P.sum Q).Regular n := fun x => RegularWithin.sum (hP x) (hQ x)

theorem SmoothFrameWithin.prodCongr {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothFrameWithin n f s x) (hg : Q.SmoothFrameWithin n g s x) :
    (P.sum Q).SmoothFrameWithin n (fun y => (f y).prodCongr (g y)) s x :=
  (hf.prod hg).push (sumρ E F)

theorem SmoothFrameAt.prodCongr {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothFrameAt n f x) (hg : Q.SmoothFrameAt n g x) :
    (P.sum Q).SmoothFrameAt n (fun y => (f y).prodCongr (g y)) x := SmoothFrameWithin.prodCongr hf hg

theorem SmoothFrameOn.prodCongr {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothFrameOn n f s) (hg : Q.SmoothFrameOn n g s) :
    (P.sum Q).SmoothFrameOn n (fun y => (f y).prodCongr (g y)) s := fun x hx => SmoothFrameWithin.prodCongr (hf x hx) (hg x hx)

theorem SmoothFrame.prodCongr {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothFrame n f) (hg : Q.SmoothFrame n g) :
    (P.sum Q).SmoothFrame n (fun y => (f y).prodCongr (g y)) := fun x => SmoothFrameWithin.prodCongr (hf x) (hg x)

theorem SmoothBundleMapWithin.arrowCongr {P' : VectorBundle X E} {Q' : VectorBundle X F}
    {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothBundleMapWithin P' n f s x) (hg : Q.SmoothBundleMapWithin Q' n g s x) :
    (P.hom Q).SmoothBundleMapWithin (P'.hom Q') n (fun y => (f y).arrowCongr (g y)) s x :=
  (hf.prod hg).push (homρ E F)

theorem SmoothBundleMapAt.arrowCongr {P' : VectorBundle X E} {Q' : VectorBundle X F}
    {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothBundleMapAt P' n f x) (hg : Q.SmoothBundleMapAt Q' n g x) :
    (P.hom Q).SmoothBundleMapAt (P'.hom Q') n (fun y => (f y).arrowCongr (g y)) x := SmoothBundleMapWithin.arrowCongr hf hg

theorem SmoothBundleMapOn.arrowCongr {P' : VectorBundle X E} {Q' : VectorBundle X F}
    {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothBundleMapOn P' n f s) (hg : Q.SmoothBundleMapOn Q' n g s) :
    (P.hom Q).SmoothBundleMapOn (P'.hom Q') n (fun y => (f y).arrowCongr (g y)) s :=
  fun x hx => SmoothBundleMapWithin.arrowCongr (hf x hx) (hg x hx)

theorem SmoothBundleMap.arrowCongr {P' : VectorBundle X E} {Q' : VectorBundle X F}
    {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothBundleMap P' n f) (hg : Q.SmoothBundleMap Q' n g) :
    (P.hom Q).SmoothBundleMap (P'.hom Q') n (fun y => (f y).arrowCongr (g y)) := fun x => SmoothBundleMapWithin.arrowCongr (hf x) (hg x)

omit [TopologicalSpace X] [Space X] in
theorem hom_pull {Y : Type*} (f : Y → X) (P : VectorBundle X E) (Q : VectorBundle X F) :
    (P.pull f).hom (Q.pull f) = (P.hom Q).pull f := rfl

omit [TopologicalSpace X] [Space X] in
@[simp] theorem hom_one_one : (1 : VectorBundle X E).hom (1 : VectorBundle X F) = 1 := rfl

theorem SmoothBundleMapWithin.prodCongr {P' : VectorBundle X E} {Q' : VectorBundle X F}
    {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothBundleMapWithin P' n f s x) (hg : Q.SmoothBundleMapWithin Q' n g s x) :
    (P.sum Q).SmoothBundleMapWithin (P'.sum Q') n (fun y => (f y).prodCongr (g y)) s x :=
  (hf.prod hg).push (sumρ E F)

theorem SmoothBundleMapAt.prodCongr {P' : VectorBundle X E} {Q' : VectorBundle X F}
    {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothBundleMapAt P' n f x) (hg : Q.SmoothBundleMapAt Q' n g x) :
    (P.sum Q).SmoothBundleMapAt (P'.sum Q') n (fun y => (f y).prodCongr (g y)) x := SmoothBundleMapWithin.prodCongr hf hg

theorem SmoothBundleMapOn.prodCongr {P' : VectorBundle X E} {Q' : VectorBundle X F}
    {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothBundleMapOn P' n f s) (hg : Q.SmoothBundleMapOn Q' n g s) :
    (P.sum Q).SmoothBundleMapOn (P'.sum Q') n (fun y => (f y).prodCongr (g y)) s :=
  fun x hx => SmoothBundleMapWithin.prodCongr (hf x hx) (hg x hx)

theorem SmoothBundleMap.prodCongr {P' : VectorBundle X E} {Q' : VectorBundle X F}
    {f : X → E ≃L[ℝ] E} {g : X → F ≃L[ℝ] F}
    (hf : P.SmoothBundleMap P' n f) (hg : Q.SmoothBundleMap Q' n g) :
    (P.sum Q).SmoothBundleMap (P'.sum Q') n (fun y => (f y).prodCongr (g y)) := fun x => SmoothBundleMapWithin.prodCongr (hf x) (hg x)

omit [TopologicalSpace X] [Space X] in
theorem sum_pull {Y : Type*} (f : Y → X) (P : VectorBundle X E) (Q : VectorBundle X F) :
    (P.pull f).sum (Q.pull f) = (P.sum Q).pull f := rfl

omit [TopologicalSpace X] [Space X] in
@[simp] theorem sum_one_one : (1 : VectorBundle X E).sum (1 : VectorBundle X F) = 1 := rfl

theorem RegularWithin.dual (hP : P.RegularWithin n s x) : P.dual.RegularWithin n s x :=
  hP.hom regularWithin_one

theorem RegularAt.dual (hP : P.RegularAt n x) : P.dual.RegularAt n x := RegularWithin.dual hP

theorem RegularOn.dual (hP : P.RegularOn n s) : P.dual.RegularOn n s := fun x hx => RegularWithin.dual (hP x hx)

theorem Regular.dual (hP : P.Regular n) : P.dual.Regular n := fun x => RegularWithin.dual (hP x)

/-! ## Sections -/

omit [TopologicalSpace X] [Space X] in
theorem frame_hom_symm_apply (P : VectorBundle X E) (Q : VectorBundle X F) (x y : X)
    (A : E →L[ℝ] F) (v : E) :
    ((P.hom Q).frame x y).symm A v = (Q.frame x y).symm (A (P.frame x y v)) := rfl

omit [TopologicalSpace X] [Space X] in
theorem frame_sum_symm_apply (P : VectorBundle X E) (Q : VectorBundle X F) (x y : X) (v : E × F) :
    ((P.sum Q).frame x y).symm v = ((P.frame x y).symm v.1, (Q.frame x y).symm v.2) := rfl

variable {f : X → E} {g : X → F} {w : X → E × F}
variable {a : X → E →L[ℝ] F} {b : X → F →L[ℝ] G}

theorem SmoothSectionWithin.clm_apply (ha : (P.hom Q).SmoothSectionWithin n a s x)
    (hf : P.SmoothSectionWithin n f s x) :
    Q.SmoothSectionWithin n (fun y => a y (f y)) s x :=
  smoothSectionWithin_of_coord (ha.smoothWithin.clm_apply hf.smoothWithin) (by
    intro y
    rw [frame_hom_symm_apply, ContinuousLinearEquiv.apply_symm_apply])

theorem SmoothSectionAt.clm_apply (ha : (P.hom Q).SmoothSectionAt n a x)
    (hf : P.SmoothSectionAt n f x) :
    Q.SmoothSectionAt n (fun y => a y (f y)) x := SmoothSectionWithin.clm_apply ha hf

theorem SmoothSectionOn.clm_apply (ha : (P.hom Q).SmoothSectionOn n a s)
    (hf : P.SmoothSectionOn n f s) :
    Q.SmoothSectionOn n (fun y => a y (f y)) s := fun x hx => SmoothSectionWithin.clm_apply (ha x hx) (hf x hx)

theorem SmoothSection.clm_apply (ha : (P.hom Q).SmoothSection n a) (hf : P.SmoothSection n f) :
    Q.SmoothSection n (fun y => a y (f y)) := fun x => SmoothSectionWithin.clm_apply (ha x) (hf x)

theorem SmoothSectionWithin.clm_comp (hb : (Q.hom R).SmoothSectionWithin n b s x)
    (ha : (P.hom Q).SmoothSectionWithin n a s x) :
    (P.hom R).SmoothSectionWithin n (fun y => b y ∘L a y) s x :=
  smoothSectionWithin_of_coord (hb.smoothWithin.clm_comp ha.smoothWithin) (by
    intro y
    ext v
    simp only [ContinuousLinearMap.comp_apply, frame_hom_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply])

theorem SmoothSectionAt.clm_comp (hb : (Q.hom R).SmoothSectionAt n b x)
    (ha : (P.hom Q).SmoothSectionAt n a x) :
    (P.hom R).SmoothSectionAt n (fun y => b y ∘L a y) x := SmoothSectionWithin.clm_comp hb ha

theorem SmoothSectionOn.clm_comp (hb : (Q.hom R).SmoothSectionOn n b s)
    (ha : (P.hom Q).SmoothSectionOn n a s) :
    (P.hom R).SmoothSectionOn n (fun y => b y ∘L a y) s := fun x hx => SmoothSectionWithin.clm_comp (hb x hx) (ha x hx)

theorem SmoothSection.clm_comp (hb : (Q.hom R).SmoothSection n b) (ha : (P.hom Q).SmoothSection n a) :
    (P.hom R).SmoothSection n (fun y => b y ∘L a y) := fun x => SmoothSectionWithin.clm_comp (hb x) (ha x)

@[jet] theorem SmoothSectionWithin.prodMk (hf : P.SmoothSectionWithin n f s x) (hg : Q.SmoothSectionWithin n g s x) :
    (P.sum Q).SmoothSectionWithin n (fun y => (f y, g y)) s x := hf.smoothWithin.prodMk hg.smoothWithin

theorem SmoothSectionAt.prodMk (hf : P.SmoothSectionAt n f x) (hg : Q.SmoothSectionAt n g x) :
    (P.sum Q).SmoothSectionAt n (fun y => (f y, g y)) x := SmoothSectionWithin.prodMk hf hg

theorem SmoothSectionOn.prodMk (hf : P.SmoothSectionOn n f s) (hg : Q.SmoothSectionOn n g s) :
    (P.sum Q).SmoothSectionOn n (fun y => (f y, g y)) s := fun x hx => SmoothSectionWithin.prodMk (hf x hx) (hg x hx)

theorem SmoothSection.prodMk (hf : P.SmoothSection n f) (hg : Q.SmoothSection n g) :
    (P.sum Q).SmoothSection n (fun y => (f y, g y)) := fun x => SmoothSectionWithin.prodMk (hf x) (hg x)

theorem SmoothSectionWithin.fst (hw : (P.sum Q).SmoothSectionWithin n w s x) :
    P.SmoothSectionWithin n (fun y => (w y).1) s x := hw.smoothWithin.fst

theorem SmoothSectionAt.fst (hw : (P.sum Q).SmoothSectionAt n w x) : P.SmoothSectionAt n
    (fun y => (w y).1) x := SmoothSectionWithin.fst hw

theorem SmoothSectionOn.fst (hw : (P.sum Q).SmoothSectionOn n w s) : P.SmoothSectionOn n (fun y => (w y).1) s := fun x hx => SmoothSectionWithin.fst (hw x hx)

theorem SmoothSection.fst (hw : (P.sum Q).SmoothSection n w) : P.SmoothSection n (fun y => (w y).1) := fun x => SmoothSectionWithin.fst (hw x)

theorem SmoothSectionWithin.snd (hw : (P.sum Q).SmoothSectionWithin n w s x) :
    Q.SmoothSectionWithin n (fun y => (w y).2) s x := hw.smoothWithin.snd

theorem SmoothSectionAt.snd (hw : (P.sum Q).SmoothSectionAt n w x) : Q.SmoothSectionAt n
    (fun y => (w y).2) x := SmoothSectionWithin.snd hw

theorem SmoothSectionOn.snd (hw : (P.sum Q).SmoothSectionOn n w s) : Q.SmoothSectionOn n (fun y => (w y).2) s := fun x hx => SmoothSectionWithin.snd (hw x hx)

theorem SmoothSection.snd (hw : (P.sum Q).SmoothSection n w) : Q.SmoothSection n (fun y => (w y).2) := fun x => SmoothSectionWithin.snd (hw x)

@[jet] theorem SmoothSectionWithin.clm_prod {c : X → E →L[ℝ] G}
    (ha : (P.hom Q).SmoothSectionWithin n a s x) (hc : (P.hom R).SmoothSectionWithin n c s x) :
    (P.hom (Q.sum R)).SmoothSectionWithin n (fun y => (a y).prod (c y)) s x :=
  smoothSectionWithin_of_coord (ha.smoothWithin.clm_prod hc.smoothWithin) (by
    intro y
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.prod_apply, frame_hom_symm_apply, frame_sum_symm_apply])

theorem SmoothSectionAt.clm_prod {c : X → E →L[ℝ] G}
    (ha : (P.hom Q).SmoothSectionAt n a x) (hc : (P.hom R).SmoothSectionAt n c x) :
    (P.hom (Q.sum R)).SmoothSectionAt n (fun y => (a y).prod (c y)) x := SmoothSectionWithin.clm_prod ha hc

theorem SmoothSectionOn.clm_prod {c : X → E →L[ℝ] G}
    (ha : (P.hom Q).SmoothSectionOn n a s) (hc : (P.hom R).SmoothSectionOn n c s) :
    (P.hom (Q.sum R)).SmoothSectionOn n (fun y => (a y).prod (c y)) s := fun x hx => SmoothSectionWithin.clm_prod (ha x hx) (hc x hx)

theorem SmoothSection.clm_prod {c : X → E →L[ℝ] G}
    (ha : (P.hom Q).SmoothSection n a) (hc : (P.hom R).SmoothSection n c) :
    (P.hom (Q.sum R)).SmoothSection n (fun y => (a y).prod (c y)) := fun x => SmoothSectionWithin.clm_prod (ha x) (hc x)

private theorem prodMap_eval (a : E →L[ℝ] F) (b : G →L[ℝ] H) (v : E × G) :
    a.prodMap b v = (a v.1, b v.2) := rfl

@[jet] theorem SmoothSectionWithin.clm_prodMap {c : X → G →L[ℝ] H}
    (ha : (P.hom Q).SmoothSectionWithin n a s x) (hc : (R.hom S).SmoothSectionWithin n c s x) :
    ((P.sum R).hom (Q.sum S)).SmoothSectionWithin n (fun y => (a y).prodMap (c y)) s x :=
  smoothSectionWithin_of_coord (ha.smoothWithin.clm_prodMap hc.smoothWithin) (by
    intro y
    apply ContinuousLinearMap.ext
    intro v
    simp only [prodMap_eval, frame_hom_symm_apply, frame_sum_symm_apply]
    rw [frame_sum, ContinuousLinearEquiv.prodCongr_apply])

theorem SmoothSectionAt.clm_prodMap {c : X → G →L[ℝ] H}
    (ha : (P.hom Q).SmoothSectionAt n a x) (hc : (R.hom S).SmoothSectionAt n c x) :
    ((P.sum R).hom (Q.sum S)).SmoothSectionAt n (fun y => (a y).prodMap (c y)) x := SmoothSectionWithin.clm_prodMap ha hc

theorem SmoothSectionOn.clm_prodMap {c : X → G →L[ℝ] H}
    (ha : (P.hom Q).SmoothSectionOn n a s) (hc : (R.hom S).SmoothSectionOn n c s) :
    ((P.sum R).hom (Q.sum S)).SmoothSectionOn n (fun y => (a y).prodMap (c y)) s :=
  fun x hx => SmoothSectionWithin.clm_prodMap (ha x hx) (hc x hx)

theorem SmoothSection.clm_prodMap {c : X → G →L[ℝ] H}
    (ha : (P.hom Q).SmoothSection n a) (hc : (R.hom S).SmoothSection n c) :
    ((P.sum R).hom (Q.sum S)).SmoothSection n (fun y => (a y).prodMap (c y)) :=
  fun x => SmoothSectionWithin.clm_prodMap (ha x) (hc x)

@[jet] theorem SmoothSectionWithin.clm_flip {c : X → E →L[ℝ] F →L[ℝ] G}
    (hc : (P.hom (Q.hom R)).SmoothSectionWithin n c s x) :
    (Q.hom (P.hom R)).SmoothSectionWithin n (fun y => (c y).flip) s x :=
  smoothSectionWithin_of_coord hc.smoothWithin.clm_flip (by
    intro y
    ext u v
    simp only [ContinuousLinearMap.flip_apply, frame_hom_symm_apply])

theorem SmoothSectionAt.clm_flip {c : X → E →L[ℝ] F →L[ℝ] G}
    (hc : (P.hom (Q.hom R)).SmoothSectionAt n c x) :
    (Q.hom (P.hom R)).SmoothSectionAt n (fun y => (c y).flip) x := SmoothSectionWithin.clm_flip hc

theorem SmoothSectionOn.clm_flip {c : X → E →L[ℝ] F →L[ℝ] G}
    (hc : (P.hom (Q.hom R)).SmoothSectionOn n c s) :
    (Q.hom (P.hom R)).SmoothSectionOn n (fun y => (c y).flip) s := fun x hx => SmoothSectionWithin.clm_flip (hc x hx)

theorem SmoothSection.clm_flip {c : X → E →L[ℝ] F →L[ℝ] G}
    (hc : (P.hom (Q.hom R)).SmoothSection n c) :
    (Q.hom (P.hom R)).SmoothSection n (fun y => (c y).flip) := fun x => SmoothSectionWithin.clm_flip (hc x)

/-- An invariant vector gives a regular constant section. -/
theorem smoothSectionWithin_const {v : E} (h : ∀ y, P.frame x y v = v) : P.SmoothSectionWithin n
    (fun _ => v) s x :=
  smoothSectionWithin_of_coord (g := fun _ => v) smoothWithin_const fun y => (P.frame x y).symm_apply_eq.mpr (h y).symm

/-- An intertwiner gives a regular bundle map. -/
theorem smoothSectionWithin_intertwiner {L : E →L[ℝ] F}
    (h : ∀ y v, L (P.frame x y v) = Q.frame x y (L v)) :
    (P.hom Q).SmoothSectionWithin n (fun _ => L) s x :=
  smoothSectionWithin_of_coord (g := fun _ => L) smoothWithin_const (by
    intro y
    ext v
    rw [frame_hom_symm_apply, h, ContinuousLinearEquiv.symm_apply_apply])

theorem smoothSectionWithin_intertwiner₂ {B : E →L[ℝ] F →L[ℝ] G}
    (h : ∀ y v w, B (P.frame x y v) (Q.frame x y w) = R.frame x y (B v w)) :
    (P.hom (Q.hom R)).SmoothSectionWithin n (fun _ => B) s x :=
  smoothSectionWithin_of_coord (g := fun _ => B) smoothWithin_const (by
    intro y
    ext v w
    simp only [frame_hom_symm_apply, h, ContinuousLinearEquiv.symm_apply_apply])

section Push
variable {A : Type*} {B : Bundle X A} {ρ : A → E ≃L[ℝ] E}
  {σ : A → F ≃L[ℝ] F} {τ : A → G ≃L[ℝ] G}

theorem smoothSection_intertwiner_push {L : E →L[ℝ] F} (h : ∀ g v, L (ρ g v) = σ g (L v)) :
    ((B.push ρ).hom (B.push σ)).SmoothSection n (fun _ => L) :=
  fun x => smoothSectionWithin_intertwiner (fun y => h (B.frame x y))

theorem smoothSection_intertwiner₂_push {T : E →L[ℝ] F →L[ℝ] G}
    (h : ∀ g v w, T (ρ g v) (σ g w) = τ g (T v w)) :
    ((B.push ρ).hom ((B.push σ).hom (B.push τ))).SmoothSection n (fun _ => T) :=
  fun x => smoothSectionWithin_intertwiner₂ (fun y => h (B.frame x y))

end Push

@[jet] theorem smoothSectionWithin_clm_id : (P.hom P).SmoothSectionWithin n (fun _ => ContinuousLinearMap.id ℝ E) s x :=
  smoothSectionWithin_intertwiner (fun _ _ => rfl)

theorem smoothSectionAt_clm_id : (P.hom P).SmoothSectionAt n
    (fun _ => ContinuousLinearMap.id ℝ E) x := smoothSectionWithin_clm_id

theorem smoothSectionOn_clm_id : (P.hom P).SmoothSectionOn n (fun _ => ContinuousLinearMap.id ℝ E) s := fun _ _ => smoothSectionWithin_clm_id

theorem smoothSection_clm_id : (P.hom P).SmoothSection n (fun _ => ContinuousLinearMap.id ℝ E) := fun _ => smoothSectionWithin_clm_id

@[jet] theorem smoothSectionWithin_clm_fst : ((P.sum Q).hom P).SmoothSectionWithin n (fun _ => ContinuousLinearMap.fst ℝ E F) s x :=
  smoothSectionWithin_intertwiner (fun _ _ => rfl)

theorem smoothSectionAt_clm_fst : ((P.sum Q).hom P).SmoothSectionAt n
    (fun _ => ContinuousLinearMap.fst ℝ E F) x := smoothSectionWithin_clm_fst

theorem smoothSectionOn_clm_fst : ((P.sum Q).hom P).SmoothSectionOn n
    (fun _ => ContinuousLinearMap.fst ℝ E F) s :=
  fun _ _ => smoothSectionWithin_clm_fst

theorem smoothSection_clm_fst : ((P.sum Q).hom P).SmoothSection n
    (fun _ => ContinuousLinearMap.fst ℝ E F) :=
  fun _ => smoothSectionWithin_clm_fst

@[jet] theorem smoothSectionWithin_clm_snd : ((P.sum Q).hom Q).SmoothSectionWithin n (fun _ => ContinuousLinearMap.snd ℝ E F) s x :=
  smoothSectionWithin_intertwiner (fun _ _ => rfl)

theorem smoothSectionAt_clm_snd : ((P.sum Q).hom Q).SmoothSectionAt n
    (fun _ => ContinuousLinearMap.snd ℝ E F) x := smoothSectionWithin_clm_snd

theorem smoothSectionOn_clm_snd : ((P.sum Q).hom Q).SmoothSectionOn n
    (fun _ => ContinuousLinearMap.snd ℝ E F) s :=
  fun _ _ => smoothSectionWithin_clm_snd

theorem smoothSection_clm_snd : ((P.sum Q).hom Q).SmoothSection n
    (fun _ => ContinuousLinearMap.snd ℝ E F) :=
  fun _ => smoothSectionWithin_clm_snd

@[jet] theorem smoothSectionWithin_clm_inl : (P.hom (P.sum Q)).SmoothSectionWithin n (fun _ => ContinuousLinearMap.inl ℝ E F) s x :=
  smoothSectionWithin_clm_id.clm_prod smoothSectionWithin_zero

theorem smoothSectionAt_clm_inl : (P.hom (P.sum Q)).SmoothSectionAt n
    (fun _ => ContinuousLinearMap.inl ℝ E F) x := smoothSectionWithin_clm_inl

theorem smoothSectionOn_clm_inl : (P.hom (P.sum Q)).SmoothSectionOn n
    (fun _ => ContinuousLinearMap.inl ℝ E F) s :=
  fun _ _ => smoothSectionWithin_clm_inl

theorem smoothSection_clm_inl : (P.hom (P.sum Q)).SmoothSection n
    (fun _ => ContinuousLinearMap.inl ℝ E F) :=
  fun _ => smoothSectionWithin_clm_inl

@[jet] theorem smoothSectionWithin_clm_inr : (Q.hom (P.sum Q)).SmoothSectionWithin n (fun _ => ContinuousLinearMap.inr ℝ E F) s x :=
  smoothSectionWithin_zero.clm_prod smoothSectionWithin_clm_id

theorem smoothSectionAt_clm_inr : (Q.hom (P.sum Q)).SmoothSectionAt n
    (fun _ => ContinuousLinearMap.inr ℝ E F) x := smoothSectionWithin_clm_inr

theorem smoothSectionOn_clm_inr : (Q.hom (P.sum Q)).SmoothSectionOn n
    (fun _ => ContinuousLinearMap.inr ℝ E F) s :=
  fun _ _ => smoothSectionWithin_clm_inr

theorem smoothSection_clm_inr : (Q.hom (P.sum Q)).SmoothSection n
    (fun _ => ContinuousLinearMap.inr ℝ E F) :=
  fun _ => smoothSectionWithin_clm_inr

theorem smoothSection_compL (P : VectorBundle X E) (Q : VectorBundle X F) (R : VectorBundle X G) :
    ((Q.hom R).hom ((P.hom Q).hom (P.hom R))).SmoothSection n
      (fun _ => ContinuousLinearMap.compL ℝ E F G) := by
  intro x
  apply smoothSectionWithin_intertwiner₂
  intro y A B
  ext v
  simp only [frame_hom, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-! ## Inverses -/

omit [TopologicalSpace X] [Space X] in
theorem frame_hom_symm (P : VectorBundle X E) (Q : VectorBundle X F) (x y : X) (L : E →L[ℝ] F) :
    ((P.hom Q).frame x y).symm L =
      ((Q.frame x y).symm : F →L[ℝ] F) ∘L (L ∘L (P.frame x y : E →L[ℝ] E)) := rfl

omit [TopologicalSpace X] [Space X] in
theorem isInvertible_frame_hom_symm {L : E →L[ℝ] F} {y : X} :
    (((P.hom Q).frame x y).symm L).IsInvertible ↔ L.IsInvertible := by
  rw [frame_hom_symm, ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv]

section Complete
variable [CompleteSpace E]

theorem SmoothSectionWithin.eventually_isInvertible (ha : (P.hom Q).SmoothSectionWithin n a s x)
    (hx : (a x).IsInvertible) :
    ∀ᶠ y in 𝓝[s] x, (a y).IsInvertible :=
  (ha.smoothWithin.continuousWithinAt.eventually
    (isOpen_isInvertible.eventually_mem (isInvertible_frame_hom_symm.mpr hx))).mono
    fun y => (isInvertible_frame_hom_symm (P := P) (Q := Q) (x := x) (y := y)).mp

@[jet] theorem SmoothSectionWithin.clm_inverse (ha : (P.hom Q).SmoothSectionWithin n a s x) (hx : (a x).IsInvertible) :
    (Q.hom P).SmoothSectionWithin n (fun y => (a y).inverse) s x :=
  smoothSectionWithin_of_coord (ha.smoothWithin.clm_inverse (isInvertible_frame_hom_symm.mpr hx)) (by
    intro y
    rw [frame_hom_symm, frame_hom_symm, ContinuousLinearMap.inverse_equiv_comp,
      ContinuousLinearMap.inverse_comp_equiv]
    rfl)

theorem SmoothSectionAt.clm_inverse (ha : (P.hom Q).SmoothSectionAt n a x) (hx : (a x).IsInvertible) :
    (Q.hom P).SmoothSectionAt n (fun y => (a y).inverse) x := SmoothSectionWithin.clm_inverse ha hx

theorem SmoothSectionOn.clm_inverse (ha : (P.hom Q).SmoothSectionOn n a s)
    (h : ∀ x ∈ s, (a x).IsInvertible) :
    (Q.hom P).SmoothSectionOn n (fun y => (a y).inverse) s :=
  fun x hx => (ha x hx).clm_inverse (h x hx)

theorem SmoothSection.clm_inverse (ha : (P.hom Q).SmoothSection n a) (h : ∀ x, (a x).IsInvertible) :
    (Q.hom P).SmoothSection n (fun y => (a y).inverse) :=
  fun x => (ha x).clm_inverse (h x)

end Complete

/-! ## Gauge action -/

variable {P' : VectorBundle X E} {u : X → E ≃L[ℝ] E}

theorem SmoothBundleMapWithin.smoothSectionWithin (hu : P.SmoothBundleMapWithin P' n u s x) :
    (P.hom P').SmoothSectionWithin n (fun y => (u y : E →L[ℝ] E)) s x :=
  SmoothWithin.cle_coe hu

theorem SmoothBundleMapAt.smoothSectionAt (hu : P.SmoothBundleMapAt P' n u x) :
    (P.hom P').SmoothSectionAt n (fun y => (u y : E →L[ℝ] E)) x :=
  SmoothBundleMapWithin.smoothSectionWithin hu

theorem SmoothBundleMapOn.smoothSectionOn (hu : P.SmoothBundleMapOn P' n u s) :
    (P.hom P').SmoothSectionOn n (fun y => (u y : E →L[ℝ] E)) s :=
  fun x hx => (hu x hx).smoothSectionWithin

theorem SmoothBundleMap.smoothSection (hu : P.SmoothBundleMap P' n u) :
    (P.hom P').SmoothSection n (fun y => (u y : E →L[ℝ] E)) :=
  fun x => (hu x).smoothSectionAt

theorem smoothBundleMapWithin_iff_smoothSectionWithin [CompleteSpace E] :
    P.SmoothBundleMapWithin P' n u s x ↔ (P.hom P').SmoothSectionWithin n (fun y => (u y : E →L[ℝ] E)) s x :=
  smoothWithin_cle_iff

theorem SmoothBundleMapWithin.cle_apply (hu : P.SmoothBundleMapWithin P' n u s x)
    (hf : P.SmoothSectionWithin n f s x) :
    P'.SmoothSectionWithin n (fun y => u y (f y)) s x :=
  hu.smoothSectionWithin.clm_apply hf

theorem SmoothBundleMapAt.cle_apply (hu : P.SmoothBundleMapAt P' n u x)
    (hf : P.SmoothSectionAt n f x) :
    P'.SmoothSectionAt n (fun y => u y (f y)) x := SmoothBundleMapWithin.cle_apply hu hf

theorem SmoothBundleMapOn.cle_apply (hu : P.SmoothBundleMapOn P' n u s)
    (hf : P.SmoothSectionOn n f s) :
    P'.SmoothSectionOn n (fun y => u y (f y)) s := fun x hx => SmoothBundleMapWithin.cle_apply (hu x hx) (hf x hx)

theorem SmoothBundleMap.cle_apply (hu : P.SmoothBundleMap P' n u) (hf : P.SmoothSection n f) :
    P'.SmoothSection n (fun y => u y (f y)) := fun x => SmoothBundleMapWithin.cle_apply (hu x) (hf x)

theorem SmoothBundleMapWithin.cle_apply_iff (hu : P.SmoothBundleMapWithin P' n u s x) :
    P'.SmoothSectionWithin n (fun y => u y (f y)) s x ↔ P.SmoothSectionWithin n f s x :=
  ⟨fun h => (hu.inv.cle_apply h).congr_of_eventuallyEq_insert
    (.of_forall fun y => ((u y).symm_apply_apply _).symm), hu.cle_apply⟩

end Bundle
end Yamabe.Manifolds

end

end

end OAI
