module

public import OAI.Yamabe.Manifolds.Bundle.SmoothConnections
public import OAI.Yamabe.Manifolds.Lie.Product
public import OAI.Yamabe.Manifolds.Lie.GeneralLinear
import OAI.Yamabe.Manifolds.Bundle.ConnectionTransport
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

/-!
# Families of connections: tensor operations

Regularity of covariant derivatives, induced connections on hom bundles,
and transport by a vector bundle isomorphism.
-/

public section
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle
open Set Filter Topology
open scoped Yamabe.NormedInstances

variable {X T : Type*} [TopologicalSpace X] [Space X] [TopologicalSpace T] [Space T]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {n m : ℕ∞} {s : Set X} {p : T} {x : X}

variable [RegularModel X ⊤]

section Prod
variable {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  {P : Bundle X G} {Q : Bundle X H}
  {A : T → Connection X G} {B : T → Connection X H}

theorem connectionCoefficient_prod
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) (hQ : Q.RegularWithin 1 s x) :
    ∀ᶠ y in 𝓝[s] x, ∀ a b,
      (P.prod Q).connectionCoefficient x (Connection.prod a b) s y =
        (P.connectionCoefficient x a s y).prod (Q.connectionCoefficient x b s y) := by
  filter_upwards [eventually_mem_nhdsWithin, hP.eventually_frame, hQ.eventually_frame]
    with y hy hP hQ a b
  unfold connectionCoefficient
  have : (P.prod Q).frame x = fun y => (P.frame x y, Q.frame x y) := rfl
  rw [this, potentialWithin_prod hy hs hP hQ]
  rfl

theorem ConnectionFamilyWithin.prod (h : P.ConnectionFamilyWithin n A s p x)
    (h' : Q.ConnectionFamilyWithin n B s p x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) (hQ : Q.RegularWithin 1 s x) :
    (P.prod Q).ConnectionFamilyWithin n (fun t => Connection.prod (A t) (B t)) s p x := by
  refine connectionFamilyWithin_iff_connectionCoefficient.mpr ?_
  refine (h.coeff.clm_prod h'.coeff).congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [(tendsto_snd_famW p).eventually (connectionCoefficient_prod hs hP hQ)]
    with z hz using hz _ _

end Prod

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {P : VectorBundle X V} {Q : VectorBundle X W}
  {A : T → VectorConnection X V} {B : T → VectorConnection X W}

theorem connectionCoefficient_hom
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) (hQ : Q.RegularWithin 1 s x) :
    ∀ᶠ y in 𝓝[s] x, ∀ a b,
      (P.hom Q).connectionCoefficient x (VectorConnection.hom a b) s y =
        ContinuousLinearMap.compL ℝ V W W ∘L Q.connectionCoefficient x b s y -
          (ContinuousLinearMap.compL ℝ V V W).flip ∘L P.connectionCoefficient x a s y := by
  filter_upwards [eventually_mem_nhdsWithin, hP.eventually_frame, hQ.eventually_frame]
    with y hy hP hQ a b
  unfold connectionCoefficient
  have : (P.hom Q).frame x = fun y => (P.frame x y).arrowCongr (Q.frame x y) := rfl
  rw [this, potentialWithin_hom hy hs hP hQ]
  rfl

theorem ConnectionFamilyWithin.hom (h : P.ConnectionFamilyWithin n A s p x)
    (h' : Q.ConnectionFamilyWithin n B s p x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) (hQ : Q.RegularWithin 1 s x) :
    (P.hom Q).ConnectionFamilyWithin n (fun t => VectorConnection.hom (A t) (B t)) s p x := by
  refine connectionFamilyWithin_iff_connectionCoefficient.mpr ?_
  refine (((smoothWithin_const (y := ContinuousLinearMap.compL ℝ V W W)).clm_comp h'.coeff).sub
      ((smoothWithin_const (y := (ContinuousLinearMap.compL ℝ V V W).flip)).clm_comp h.coeff))
    |>.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [(tendsto_snd_famW p).eventually (connectionCoefficient_hom hs hP hQ)]
    with z hz using hz _ _

/-! ### Covariant derivatives -/

/-- Covariant derivative in a fixed frame. -/
theorem covariantDerivativeWithin_connectionCoefficient {y : X} (hy : y ∈ s)
    (hs : UniqueDiffOnLeaves s)
    (hP : P.frame y y = 1) (hf : P.SmoothFrameWithin 1 (P.frame x) s y)
    (a : VectorConnection X V) {v : X → V} (hv : P.SmoothSectionWithin 1 v s y) :
    (((tangentBundle X).hom P).frame x y).symm (P.covariantDerivativeWithin a v s y) =
      diffWithin (fun z => (P.frame x z).symm (v z)) s y ∘L
        ((tangentBundle X).frame x y).toContinuousLinearMap +
      (P.connectionCoefficient x a s y).flip ((P.frame x y).symm (v y)) := by
  change ((P.frame x y).symm.toContinuousLinearMap ∘L P.covariantDerivativeWithin a v s y) ∘L
    ((tangentBundle X).frame x y).toContinuousLinearMap = _
  rw [← covariantDerivativeWithin_potentialWithin hy hs hP hf hv, one_covariantDerivativeWithin, ContinuousLinearMap.add_comp]
  rfl

omit [CompleteSpace V] in
theorem smoothWithin_diffWithin_right_famW {u : T × X → V}
    (hu : SmoothWithin (n+1) u (Prod.snd ⁻¹' s) (p,x))
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) :
    SmoothWithin n (fun z => diffWithin (fun y => u (z.1,y)) s z.2 ∘L
      ((tangentBundle X).frame x z.2).toContinuousLinearMap) (Prod.snd ⁻¹' s) (p,x) := by
  have hset : Prod.snd ⁻¹' s = (univ : Set T) ×ˢ s := by ext; simp
  rw [hset] at hu ⊢
  have hd := hu.smoothSectionWithin_diffWithin_right (m := n) le_rfl ⟨trivial,hx⟩ hs
  rw [tangentBundle_self] at hd
  exact hd

omit [CompleteSpace V] [RegularModel X ⊤] in
private theorem sliceVW {v : T → X → V}
    (hv : (P.pull Prod.snd).SmoothSectionWithin n (fun z => v z.1 z.2) (Prod.snd ⁻¹' s) (p,x)) :
    P.SmoothSectionWithin n (v p) s x :=
  hv.pull (p := Prod.mk p) (smoothWithin_const.prodMk smoothWithin_id) (fun _ h => h)

/-- Acting on a family of sections. -/
theorem ConnectionFamilyWithin.covariantDerivativeWithin (h : P.ConnectionFamilyWithin n A s p x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin ⊤ s x)
    {v : T → X → V}
    (hv : (P.pull Prod.snd).SmoothSectionWithin (n+1) (fun z => v z.1 z.2) (Prod.snd ⁻¹' s) (p,x)) :
    (((tangentBundle X).hom P).pull Prod.snd).SmoothSectionWithin n
      (fun z => P.covariantDerivativeWithin (A z.1) (v z.1) s z.2) (Prod.snd ⁻¹' s) (p,x) := by
  have hv' : SmoothWithin (n+1) (fun z => (P.frame x z.2).symm (v z.1 z.2)) (Prod.snd ⁻¹' s) (p,x) := hv
  unfold SmoothSectionWithin
  refine ((smoothWithin_diffWithin_right_famW hv' hx hs).add
      (h.coeff.clm_flip.clm_apply (hv'.of_le (by simp))))
    |>.congr_of_eventuallyEq_of_mem ?_ hx
  have ht := tendsto_snd_famW p (s := s) (x := x)
  have hg : (P.pull Prod.snd).RegularWithin (n+1) (Prod.snd ⁻¹' s) (p,x) :=
    (hP.of_le le_top).pull smoothWithin_id.snd (fun _ h => h)
  filter_upwards [eventually_mem_nhdsWithin, ht.eventually hP.eventually,
      ht.eventually hP.eventually_frame, hv.eventually hg]
    with z hz hP hf hv
  exact covariantDerivativeWithin_connectionCoefficient (show z.2 ∈ s from hz) hs hP.1 (hf.of_le le_top) _
    ((sliceVW (v := v) hv).of_le (by simp))

/-! ### Transport -/

/-- Transport by a parameter-dependent bundle isomorphism.

Subtract a fixed connection on the target, obtained by transport on
the slice at the basepoint of the parameter space. The difference
can be expressed by a covariant derivative. -/
theorem ConnectionFamilyWithin.transportWithin (h : P.ConnectionFamilyWithin n A s p x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin ⊤ s x) (hQ : Q.RegularWithin ⊤ s x)
    {u : T → X → V ≃L[ℝ] W}
    (hu : ((P.hom Q).pull Prod.snd).SmoothSectionWithin (n+1)
      (fun z => (u z.1 z.2).toContinuousLinearMap) (Prod.snd ⁻¹' s) (p,x)) :
    Q.ConnectionFamilyWithin n (fun t => P.transportWithin Q (u t) (A t) s) s p x := by
  let v := fun t y => (u t y).toContinuousLinearMap
  let b := P.transportWithin Q (u p) (A p) s
  have hb : Q.ConnectionFamilyWithin n (fun _ => b) s p x :=
    (h.smoothConnectionWithin.transportWithin hx hs (hP.of_le le_top) (hQ.of_le le_top)
      (sliceVW (v := v) hu)).connectionFamilyWithin
  let D := fun z : T × X => (P.hom Q).covariantDerivativeWithin (VectorConnection.hom (A z.1) b) (v z.1) s z.2
  have hD : (((tangentBundle X).pull Prod.snd).hom
      ((P.pull Prod.snd).hom (Q.pull Prod.snd))).SmoothSectionWithin n D (Prod.snd ⁻¹' s) (p,x) :=
    (h.hom hb hx hs (hP.of_le le_top) (hQ.of_le le_top)).covariantDerivativeWithin
      hx hs (hP.hom hQ) (v := v) hu
  have hv : ((Q.pull Prod.snd).hom (P.pull Prod.snd)).SmoothSectionWithin n
      (fun z => (u z.1 z.2).symm.toContinuousLinearMap) (Prod.snd ⁻¹' s) (p,x) := by
    have hu' : ((P.pull Prod.snd).hom (Q.pull Prod.snd)).SmoothSectionWithin n
        (fun z => (u z.1 z.2).toContinuousLinearMap) (Prod.snd ⁻¹' s) (p,x) :=
      hu.of_le (by simp)
    simpa only [ContinuousLinearMap.inverse_equiv] using hu'.clm_inverse ⟨_,rfl⟩
  refine hb.of_sub ?_
  rw [ad_gl]
  refine (hD.clm_flip.clm_comp hv).clm_flip.neg.congr_of_mem ?_ hx
  intro z _
  apply ContinuousLinearMap.ext
  intro ξ
  apply ContinuousLinearMap.ext
  intro w
  change _ = -(D z ξ ((u z.1 z.2).symm w))
  unfold D v
  rw [covariantDerivativeWithin_of_cle, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [← neg_apply, ← neg_apply, neg_sub]

end Yamabe.Manifolds.Bundle

end

end OAI
