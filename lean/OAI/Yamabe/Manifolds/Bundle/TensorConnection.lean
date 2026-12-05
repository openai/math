module

public import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.DifferentiateNormedSpaces
import OAI.Yamabe.Manifolds.Lie.MatrixAdjoint
public import OAI.Yamabe.Manifolds.SmoothGroupHom.Representation
import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative
public import OAI.Yamabe.Manifolds.Lie.Product
public import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative

namespace OAI

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Set Filter Topology

namespace Yamabe.Manifolds
variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Model Y F]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace VectorConnection
variable (A : VectorConnection X V) (B : VectorConnection X W)

theorem hom_apply (x : X) (z : E) (l : V →L[ℝ] W) :
    A.hom B x z l = (B x z) ∘L l - l ∘L A x z := rfl

theorem sum_apply (x : X) (z : E) :
    A.sum B x z = (A x z).prodMap (B x z) := rfl

theorem pullWithin_hom (f : Y → X) (s : Set Y) :
    Connection.pullWithin f s (A.hom B) =
      hom (Connection.pullWithin f s A) (Connection.pullWithin f s B) := by
  ext; rfl

theorem pullWithin_sum (f : Y → X) (s : Set Y) :
    Connection.pullWithin f s (A.sum B) =
      sum (Connection.pullWithin f s A) (Connection.pullWithin f s B) := by
  ext <;> rfl

end VectorConnection

namespace Connection

theorem ad_gl [CompleteSpace V] (A : VectorConnection X V) :
    ad (V ≃L[ℝ] V) A = A.hom A := by
  ext x z l : 3
  exact Lie.ad_gl (A x z) l

@[simp] theorem push_fst (A : Connection X G) (B : Connection X H) :
    push (SmoothGroupHom.fst G H) (prod A B) = A := by
  funext x; rw [push_apply, SmoothGroupHom.dLie_fst]; rfl

@[simp] theorem push_snd (A : Connection X G) (B : Connection X H) :
    push (SmoothGroupHom.snd G H) (prod A B) = B := by
  funext x; rw [push_apply, SmoothGroupHom.dLie_snd]; rfl

variable [CompleteSpace V] [CompleteSpace W]
    (ρ : G →G (V ≃L[ℝ] V)) (σ : G →G (W ≃L[ℝ] W))

theorem push_arrowGL (A : Connection X G) :
    push (ρ.arrowGL σ) A = VectorConnection.hom (push ρ A) (push σ A) := by
  ext x z L v
  exact SmoothGroupHom.dLie_arrowGL ρ σ (A x z) L v

theorem push_prodGL (A : Connection X G) :
    push (ρ.prodGL σ) A = VectorConnection.sum (push ρ A) (push σ A) := by
  funext x
  exact ContinuousLinearMap.ext fun z =>
    ContinuousLinearMap.ext fun w => SmoothGroupHom.dLie_prodGL ρ σ (A x z) w

variable (A : VectorConnection X V) (B : VectorConnection X W)

theorem push_prod_arrowGL :
    push ((SmoothGroupHom.fst (V ≃L[ℝ] V) (W ≃L[ℝ] W)).arrowGL (SmoothGroupHom.snd _ _)) (prod A B) = A.hom B := by
  rw [push_arrowGL, push_fst, push_snd]

theorem push_prod_prodGL :
    push ((SmoothGroupHom.fst (V ≃L[ℝ] V) (W ≃L[ℝ] W)).prodGL (SmoothGroupHom.snd _ _)) (prod A B) = A.sum B := by
  rw [push_prodGL, push_fst, push_snd]

end Connection

namespace Bundle
variable {s : Set X} {x : X} {n : ℕ∞}
variable [RegularModel X 1]

section
variable {P : Bundle X G} {Q : Bundle X H} {A : Connection X G} {B : Connection X H}
    {g : X → G} {h : X → H}

theorem gaugeWithin_prod {P' : Bundle X G} {Q' : Bundle X H}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hg : P.SmoothBundleMapWithin P' 1 g s x) (hh : Q.SmoothBundleMapWithin Q' 1 h s x) :
    (P.prod Q).gaugeWithin (P'.prod Q') (fun y => (g y, h y)) (Connection.prod A B) s x =
      Connection.prod (P.gaugeWithin P' g A s) (Q.gaugeWithin Q' h B s) x := by
  ext z
  · have h := (gaugeWithin_push (SmoothGroupHom.fst G H) hx hs (hg.prod hh) (Connection.prod A B)).symm
    rw [Connection.push_fst, Connection.push_apply, SmoothGroupHom.dLie_fst] at h
    exact DFunLike.congr_fun h z
  · have h := (gaugeWithin_push (SmoothGroupHom.snd G H) hx hs (hg.prod hh) (Connection.prod A B)).symm
    rw [Connection.push_snd, Connection.push_apply, SmoothGroupHom.dLie_snd] at h
    exact DFunLike.congr_fun h z

theorem potentialWithin_prod (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hg : P.SmoothFrameWithin 1 g s x) (hh : Q.SmoothFrameWithin 1 h s x) :
    (P.prod Q).potentialWithin (fun y => (g y, h y)) (Connection.prod A B) s x =
      Connection.prod (P.potentialWithin g A s) (Q.potentialWithin h B s) x := by
  unfold potentialWithin
  exact gaugeWithin_prod (A := A) (B := B) (P := P) (Q := Q) (P' := 1) (Q' := 1)
    (g := g⁻¹) (h := h⁻¹) hx hs hg.smoothBundleMapWithin.inv hh.smoothBundleMapWithin.inv

@[aos, jet]
theorem SmoothConnectionWithin.prod (hA : P.SmoothConnectionWithin n A s x)
    (hB : Q.SmoothConnectionWithin n B s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 1 s x) (hQ : Q.RegularWithin 1 s x) :
    (P.prod Q).SmoothConnectionWithin n (Connection.prod A B) s x := by
  let pot := Connection.prod (P.potentialWithin (P.frame x) A s) (Q.potentialWithin (Q.frame x) B s)
  have hp : ((tangentBundle X).hom 1).SmoothSectionWithin n pot s x :=
    SmoothWithin.clm_prod hA hB
  have he : (P.prod Q).potentialWithin ((P.prod Q).frame x) (Connection.prod A B) s =ᶠ[𝓝[s] x] pot := by
    filter_upwards [eventually_mem_nhdsWithin, hP.eventually_frame,
      hQ.eventually_frame] with y hy hp hq
    exact potentialWithin_prod hy hs hp hq
  exact hp.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hx)

end

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
section
variable {P : VectorBundle X V} {Q : VectorBundle X W} {R : VectorBundle X U}
    {A : VectorConnection X V} {B : VectorConnection X W} {C : VectorConnection X U}
    {v : X → V} {w : X → W} {a : X → V →L[ℝ] W} {b : X → W →L[ℝ] U}

theorem covariantDerivativeWithin_pair (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hv : P.SmoothSectionWithin 1 v s x) (hw : Q.SmoothSectionWithin 1 w s x) :
    (P.sum Q).covariantDerivativeWithin (A.sum B) (fun y => (v y, w y)) s x =
      (P.covariantDerivativeWithin A v s x).prod (Q.covariantDerivativeWithin B w s x) := by
  rw [covariantDerivativeWithin,
    show (fun y => ((P.sum Q).frame x y).symm (v y, w y)) =
      (fun y => ((P.frame x y).symm (v y), (Q.frame x y).symm (w y))) by rfl,
    diffWithin_prodMk hx hs hv hw]
  rfl

theorem covariantDerivativeWithin_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    (ha : (P.hom Q).SmoothSectionWithin 1 a s x) (hv : P.SmoothSectionWithin 1 v s x)
    (A : VectorConnection X V) (B : VectorConnection X W) (z : E) :
    Q.covariantDerivativeWithin B (fun y => a y (v y)) s x z =
      (P.hom Q).covariantDerivativeWithin (A.hom B) a s x z (v x) + a x (P.covariantDerivativeWithin A v s x z) := by
  rw [covariantDerivativeWithin, covariantDerivativeWithin, covariantDerivativeWithin,
    show (fun y => (Q.frame x y).symm (a y (v y))) =
      (fun y => (((P.hom Q).frame x y).symm (a y)) ((P.frame x y).symm (v y))) by
        funext y; simp,
    add_apply, diffWithin_clm_apply_apply hx hs ha hv]
  simp [hP, hQ, VectorConnection.hom_apply]
  abel

/-- Test connection equations on Hom bundles by applying regular sections. -/
theorem covariantDerivativeWithin_eq_of_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    (ha : (P.hom Q).SmoothSectionWithin 1 a s x)
    {z : E} {L : V →L[ℝ] W}
    (h : ∀ v, P.SmoothSectionWithin 1 v s x → Q.covariantDerivativeWithin B (fun y => a y (v y)) s x z =
      L (v x) + a x (P.covariantDerivativeWithin A v s x z)) :
    (P.hom Q).covariantDerivativeWithin (A.hom B) a s x z = L := by
  ext v
  let f := fun y => P.frame x y v
  have hf : P.SmoothSectionWithin 1 f s x := by
    unfold SmoothSectionWithin
    simp only [f, ContinuousLinearEquiv.symm_apply_apply]
    exact smoothWithin_const
  have := add_right_cancel ((covariantDerivativeWithin_apply hx hs hP hQ ha hf A B z).symm.trans (h f hf))
  simpa [f, hP] using this

omit [RegularModel X 1] in
theorem covariantDerivativeWithin_id :
    (P.hom P).covariantDerivativeWithin (A.hom A) (fun _ => ContinuousLinearMap.id ℝ V) s x = 0 := by
  have : (fun y => ((P.hom P).frame x y).symm (ContinuousLinearMap.id ℝ V)) =
      fun _ => ContinuousLinearMap.id ℝ V := by
    ext; simp
  rw [covariantDerivativeWithin, this, diffWithin_const]
  ext; simp [VectorConnection.hom_apply]

theorem covariantDerivativeWithin_comp (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1) (hR : R.frame x x = 1)
    (hb : (Q.hom R).SmoothSectionWithin 1 b s x) (ha : (P.hom Q).SmoothSectionWithin 1 a s x)
    (A : VectorConnection X V) (B : VectorConnection X W) (C : VectorConnection X U) (z : E) :
    (P.hom R).covariantDerivativeWithin (A.hom C) (fun y => b y ∘L a y) s x z =
      ((Q.hom R).covariantDerivativeWithin (B.hom C) b s x z) ∘L a x +
      b x ∘L ((P.hom Q).covariantDerivativeWithin (A.hom B) a s x z) := by
  apply covariantDerivativeWithin_eq_of_apply hx hs hP hR (hb.clm_comp ha)
  intro v hv
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  rw [covariantDerivativeWithin_apply hx hs hQ hR hb (ha.clm_apply hv) B C,
    covariantDerivativeWithin_apply hx hs hP hQ ha hv A B, map_add, add_assoc]

/-- Naturality under an intertwining operator: it respects the bundle frames
and connection forms, so commutes with covariant differentiation. -/
theorem covariantDerivativeWithin_intertwiner (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (L : V →L[ℝ] W) (hv : P.SmoothSectionWithin 1 v s x)
    (h : ∀ y a, L (P.frame x y a) = Q.frame x y (L a))
    (hAB : ∀ z a, L (A x z a) = B x z (L a)) (z : E) :
    Q.covariantDerivativeWithin B (fun y => L (v y)) s x z = L (P.covariantDerivativeWithin A v s x z) := by
  have hL : SmoothWithin 1 (fun _ => L) s x := smoothWithin_const
  have he : (fun y => (Q.frame x y).symm (L (v y))) =
      fun y => L ((P.frame x y).symm (v y)) := by
    ext y
    rw [ContinuousLinearEquiv.symm_apply_eq, ← h, ContinuousLinearEquiv.apply_symm_apply]
  rw [covariantDerivativeWithin, he, add_apply, diffWithin_clm_apply_apply hx hs hL hv]
  simp [covariantDerivativeWithin, diffWithin_const, hAB]

theorem covariantDerivativeWithin_flip (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    {f : X → V →L[ℝ] W →L[ℝ] U}
    (hf : (P.hom (Q.hom R)).SmoothSectionWithin 1 f s x)
    (z : E) :
    (Q.hom (P.hom R)).covariantDerivativeWithin (B.hom (A.hom C)) (fun y => (f y).flip) s x z =
      ((P.hom (Q.hom R)).covariantDerivativeWithin (A.hom (B.hom C)) f s x z).flip := by
  let L := (ContinuousLinearMap.flipₗᵢ ℝ V W U).toContinuousLinearEquiv.toContinuousLinearMap
  refine covariantDerivativeWithin_intertwiner (Q := Q.hom (P.hom R))
    (A := A.hom (B.hom C)) (B := B.hom (A.hom C)) hx hs L hf
    (fun _ _ => rfl) (fun t g => ?_) z
  ext w v
  exact sub_right_comm (C x t (g v w)) (g v (B x t w)) (g (A x t v) w)

theorem covariantDerivativeWithin_precomp (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1) (hR : R.frame x x = 1)
    (ha : (P.hom Q).SmoothSectionWithin 1 a s x)
    (z : E) :
    ((Q.hom R).hom (P.hom R)).covariantDerivativeWithin ((B.hom C).hom (A.hom C))
      (fun y => (ContinuousLinearMap.compL ℝ V W U).flip (a y)) s x z =
      (ContinuousLinearMap.compL ℝ V W U).flip
        ((P.hom Q).covariantDerivativeWithin (A.hom B) a s x z) := by
  apply covariantDerivativeWithin_eq_of_apply hx hs (by rw [frame_hom, hQ, hR]; rfl)
    (by rw [frame_hom, hP, hR]; rfl) ((smoothSection_compL P Q R).smoothSectionWithin.clm_flip.clm_apply ha)
  intro b hb
  rw [add_comm]
  exact covariantDerivativeWithin_comp hx hs hP hQ hR hb ha A B C z

theorem covariantDerivativeWithin_postcomp (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1) (hR : R.frame x x = 1)
    (hb : (Q.hom R).SmoothSectionWithin 1 b s x)
    (z : E) :
    ((P.hom Q).hom (P.hom R)).covariantDerivativeWithin ((A.hom B).hom (A.hom C))
      (fun y => ContinuousLinearMap.compL ℝ V W U (b y)) s x z =
      ContinuousLinearMap.compL ℝ V W U
        ((Q.hom R).covariantDerivativeWithin (B.hom C) b s x z) := by
  apply covariantDerivativeWithin_eq_of_apply hx hs (by rw [frame_hom, hP, hQ]; rfl)
    (by rw [frame_hom, hP, hR]; rfl) ((smoothSection_compL P Q R).smoothSectionWithin.clm_apply hb)
  intro a ha
  exact covariantDerivativeWithin_comp hx hs hP hQ hR hb ha A B C z

variable [CompleteSpace V] [CompleteSpace W]

@[aos, jet]
theorem SmoothConnectionWithin.hom (hA : P.SmoothConnectionWithin n A s x)
    (hB : Q.SmoothConnectionWithin n B s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 1 s x) (hQ : Q.RegularWithin 1 s x) :
    (P.hom Q).SmoothConnectionWithin n (A.hom B) s x := by
  rw [← Connection.push_prod_arrowGL]
  exact (hA.prod hB hx hs hP hQ).push ((SmoothGroupHom.fst _ _).arrowGL (SmoothGroupHom.snd _ _)) hx hs (hP.prod hQ)

@[aos, jet]
theorem SmoothConnectionWithin.sum (hA : P.SmoothConnectionWithin n A s x)
    (hB : Q.SmoothConnectionWithin n B s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 1 s x) (hQ : Q.RegularWithin 1 s x) :
    (P.sum Q).SmoothConnectionWithin n (A.sum B) s x := by
  rw [← Connection.push_prod_prodGL]
  exact (hA.prod hB hx hs hP hQ).push ((SmoothGroupHom.fst _ _).prodGL (SmoothGroupHom.snd _ _)) hx hs (hP.prod hQ)

omit [TopologicalSpace X] [Space X] in
theorem ad_gl (P : VectorBundle X V) : P.ad = P.hom P := by
  ext
  simp [ad, Lie.Ad_gl]
  rfl

variable {P' : VectorBundle X V} {Q' : VectorBundle X W} {g : X → V ≃L[ℝ] V} {h : X → W ≃L[ℝ] W}

theorem gaugeWithin_hom (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hg : P.SmoothBundleMapWithin P' 1 g s x) (hh : Q.SmoothBundleMapWithin Q' 1 h s x) :
    (P.hom Q).gaugeWithin (P'.hom Q') (fun y => (g y).arrowCongr (h y)) (A.hom B) s x =
      VectorConnection.hom (P.gaugeWithin P' g A s) (Q.gaugeWithin Q' h B s) x := by
  have hpush := gaugeWithin_push ((SmoothGroupHom.fst _ _).arrowGL (SmoothGroupHom.snd _ _)) hx hs
    (hg.prod hh) (Connection.prod A B)
  rw [Connection.push_prod_arrowGL, Connection.push_apply, gaugeWithin_prod hx hs hg hh,
    ← Connection.push_apply, Connection.push_prod_arrowGL] at hpush
  exact hpush

theorem potentialWithin_hom (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hg : P.SmoothFrameWithin 1 g s x) (hh : Q.SmoothFrameWithin 1 h s x) :
    (P.hom Q).potentialWithin (fun y => (g y).arrowCongr (h y)) (A.hom B) s x =
      VectorConnection.hom (P.potentialWithin g A s) (Q.potentialWithin h B s) x := by
  unfold potentialWithin
  exact gaugeWithin_hom (A := A) (B := B) (P := P) (Q := Q) (P' := 1) (Q' := 1)
    (g := g⁻¹) (h := h⁻¹) hx hs hg.smoothBundleMapWithin.inv hh.smoothBundleMapWithin.inv

theorem gaugeWithin_sum (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hg : P.SmoothBundleMapWithin P' 1 g s x) (hh : Q.SmoothBundleMapWithin Q' 1 h s x) :
    (P.sum Q).gaugeWithin (P'.sum Q') (fun y => (g y).prodCongr (h y)) (A.sum B) s x =
      VectorConnection.sum (P.gaugeWithin P' g A s) (Q.gaugeWithin Q' h B s) x := by
  have hpush := gaugeWithin_push ((SmoothGroupHom.fst _ _).prodGL (SmoothGroupHom.snd _ _)) hx hs
    (hg.prod hh) (Connection.prod A B)
  rw [Connection.push_prod_prodGL, Connection.push_apply, gaugeWithin_prod hx hs hg hh,
    ← Connection.push_apply, Connection.push_prod_prodGL] at hpush
  exact hpush

theorem potentialWithin_sum (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hg : P.SmoothFrameWithin 1 g s x) (hh : Q.SmoothFrameWithin 1 h s x) :
    (P.sum Q).potentialWithin (fun y => (g y).prodCongr (h y)) (A.sum B) s x =
      VectorConnection.sum (P.potentialWithin g A s) (Q.potentialWithin h B s) x := by
  unfold potentialWithin
  exact gaugeWithin_sum (A := A) (B := B) (P := P) (Q := Q) (P' := 1) (Q' := 1)
    (g := g⁻¹) (h := h⁻¹) hx hs hg.smoothBundleMapWithin.inv hh.smoothBundleMapWithin.inv

end

variable [CompleteSpace V] [CompleteSpace W] [CompleteSpace U]

variable (P : Bundle X G) (A : Connection X G)
variable (ρ : G →G (V ≃L[ℝ] V)) (σ : G →G (W ≃L[ℝ] W)) (τ : G →G (U ≃L[ℝ] U))

omit [RegularModel X 1] in
theorem covariantDerivativeWithin_invariant (s : Set X)
    (v : V) (hv : ∀ g, ρ g v = v) :
    (P.push ρ).covariantDerivativeWithin (Connection.push ρ A) (fun _ => v) s = 0 := by
  funext x
  have he : (fun y => ((P.push ρ).frame x y).symm v) = fun _ => v := by
    funext y; rw [frame_push]
    exact (ρ _).symm_apply_eq.mpr (hv _).symm
  rw [covariantDerivativeWithin, he, diffWithin_const, zero_add]
  ext z
  exact (ρ.hasDerivAt_expGL_apply (A x z) v).unique (by simp only [hv]; exact hasDerivAt_const ..)

omit [RegularModel X 1] in
theorem covariantDerivativeWithin_equiv (s : Set X)
    (L : V →L[ℝ] W) (h : ∀ g v, L (ρ g v) = σ g (L v)) :
    ((P.push ρ).hom (P.push σ)).covariantDerivativeWithin
      (VectorConnection.hom (Connection.push ρ A) (Connection.push σ A))
      (fun _ => L) s = 0 := by
  rw [← Connection.push_arrowGL]
  refine covariantDerivativeWithin_invariant P A (ρ.arrowGL σ) s L ?_
  intro g; ext
  simp [← h]

omit [RegularModel X 1] in
theorem covariantDerivativeWithin_equiv₂ (s : Set X)
    (L : V →L[ℝ] W →L[ℝ] U)
    (h : ∀ g v w, L (ρ g v) (σ g w) = τ g (L v w)) :
    ((P.push ρ).hom ((P.push σ).hom (P.push τ))).covariantDerivativeWithin
      (VectorConnection.hom (Connection.push ρ A) (VectorConnection.hom (Connection.push σ A) (Connection.push τ A)))
      (fun _ => L) s = 0 := by
  rw [← Connection.push_arrowGL]
  refine covariantDerivativeWithin_equiv P A ρ (σ.arrowGL τ) s L ?_
  intro g v; ext
  simp [← h]

variable {v : X → V} {w : X → W}

theorem covariantDerivativeWithin_equiv_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1)
    (L : V →L[ℝ] W) (h : ∀ g v, L (ρ g v) = σ g (L v))
    (hv : (P.push ρ).SmoothSectionWithin 1 v s x) (z : E) :
    (P.push σ).covariantDerivativeWithin (Connection.push σ A) (fun y => L (v y)) s x z =
      L ((P.push ρ).covariantDerivativeWithin (Connection.push ρ A) v s x z) := by
  have hl : ((P.push ρ).hom (P.push σ)).SmoothSectionWithin 1 (fun _ => L) s x :=
    smoothSectionWithin_intertwiner fun y => h _
  rw [covariantDerivativeWithin_apply hx hs (by simp [hP]) (by simp [hP]) hl hv (Connection.push ρ A),
    covariantDerivativeWithin_equiv P A ρ σ s L h]
  exact zero_add _

theorem covariantDerivativeWithin_equiv₂_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1)
    (L : V →L[ℝ] W →L[ℝ] U) (h : ∀ g v w, L (ρ g v) (σ g w) = τ g (L v w))
    (hv : (P.push ρ).SmoothSectionWithin 1 v s x) (hw : (P.push σ).SmoothSectionWithin 1 w s x) (z : E) :
    (P.push τ).covariantDerivativeWithin (Connection.push τ A) (fun y => L (v y) (w y)) s x z =
      L ((P.push ρ).covariantDerivativeWithin (Connection.push ρ A) v s x z) (w x) +
        L (v x) ((P.push σ).covariantDerivativeWithin (Connection.push σ A) w s x z) := by
  have hl : ((P.push ρ).hom ((P.push σ).hom (P.push τ))).SmoothSectionWithin 1 (fun _ => L) s x :=
    smoothSectionWithin_intertwiner₂ fun y => h _
  rw [covariantDerivativeWithin_apply hx hs (by simp [hP]) (by simp [hP]) (hl.clm_apply hv) hw (Connection.push σ A),
    covariantDerivativeWithin_apply hx hs (by simp [hP]) (by simp [frame_hom, hP]; rfl) hl hv (Connection.push ρ A),
    covariantDerivativeWithin_equiv₂ P A ρ σ τ s L h]
  simp

end Bundle
end Yamabe.Manifolds

end

end OAI
