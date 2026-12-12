module

public import OAI.Yamabe.Fredholm.SegmentTransport
public import OAI.Yamabe.Fredholm.ComplexDeterminant

/-!
# Continuity of the complex determinant orientation

First treat surjective operators using their kernels. Complex stabilization extends continuity to
general Fredholm operators and gives compatibility with transport.
-/

namespace OAI

public section
namespace Yamabe.Fredholm
open ContinuousLinearMap Function Filter Topology unitInterval

variable {X : Type*} {l : Filter X} {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {L M : E →L[ℝ] F}

variable {J : E →L[ℝ] E} {K : F →L[ℝ] F} {A : V →L[ℝ] V}
variable {f : X → E →L[ℝ] F} {j : X → E →L[ℝ] E} {k : X → F →L[ℝ] F}

open DetOrientation

namespace DeterminantLimit

variable [CompleteSpace E] [CompleteSpace F]

private theorem complex_surj (hL : L.IsFredholm) (hs : Surjective L)
    (hf : Tendsto f l (𝓝 L)) (hj : JointConvergence l j J)
    (h : IsComplex L J K) (he : ∀ᶠ i in l, IsComplex (f i) (j i) (k i)) :
    DeterminantLimit l f (fun i => complex _ (j i) (k i)) L (complex L J K) := by
  obtain ⟨c⟩ := has_chart hL hs hf
  rw [surjective_iff hL hf hs, surj_complex h hs]
  refine (SubspaceLimit.complex (Js := fun i => ((f i).kerMap _ (j i)).toLinearMap)
    c (he.mono fun _ hi => hi.ker_sq) h.ker_sq ?_).congr ?_
  · intro x y hxy
    change Tendsto _ _ (𝓝 (L.kerMap L J y).val)
    rw [kerMap_apply h.comm]
    exact (hj hxy).congr' (he.mono fun i hi => (kerMap_apply hi.comm (x i)).symm)
  · filter_upwards [he, hf.eventually (hL.eventually_surjective hs)] with i hi hs
    exact (surj_complex hi hs).symm

private theorem complex_of_stabilization [FiniteDimensional ℝ V]
    (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L)) (hj : JointConvergence l j J)
    (h : IsComplex L J K) (he : ∀ᶠ i in l, IsComplex (f i) (j i) (k i))
    {C : V →L[ℝ] F} {c : X → V →L[ℝ] F} (hc : Tendsto c l (𝓝 C))
    (hs : Surjective (L.coprod C))
    (hC : IsComplex C A K) (hec : ∀ᶠ i in l, IsComplex (c i) A (k i)) :
    DeterminantLimit l f (fun i => complex _ (j i) (k i)) L (complex L J K) := by
  apply (aug_iff hL hf hc (LinearOrientation.complex A.toLinearMap)).mp
  rw [augment_complex hL h hC.sq hC.comm]
  refine (complex_surj (hL.coprod C) hs (hf.clmCoprodBlock hc)
    (hj.prodMap JointConvergence.const) (h.coprod hC.sq hC.comm)
    ((he.and hec).mono fun i hi => hi.1.coprod hi.2.sq hi.2.comm)).congr ?_
  filter_upwards [eventually_fredholm hL hf, he, hec] with i hfi hi hc
  exact (augment_complex hfi hi hc.sq hc.comm).symm

/-- Continuous complex orientation. The domain complex structures should converge
on converging vectors, codomain ones need only converge pointwise. -/
theorem complex_joint (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L))
    (hj : JointConvergence l j J) (hk : ∀ y, Tendsto (fun i => k i y) l (𝓝 (K y)))
    (h : IsComplex L J K) (he : ∀ᶠ i in l, IsComplex (f i) (j i) (k i)) :
    DeterminantLimit l f (fun i => complex _ (j i) (k i)) L (complex L J K) := by
  obtain ⟨n, D, hD⟩ := hL.exists_column
  -- Double the columns D: also include their images under
  -- the (possibly varying) codomain complex structure.
  let W := Fin n → ℝ
  let R := (-snd ℝ W W).prod (fst ℝ W W)
  let C (B : F →L[ℝ] F) := D.coprod (B.comp D)
  have hc : Tendsto (fun i => C (k i)) l (𝓝 (C K)) :=
    tendsto_const_nhds.clmCoprodBlock (tendsto_clm_finiteDimensional fun x => hk (D x))
  have hs : Surjective (L.coprod (C K)) := by
    intro y
    obtain ⟨⟨x, w⟩, rfl⟩ := hD y
    refine ⟨(x, w, 0), ?_⟩
    change L x + (D w + (K.comp D) 0) = L x + D w
    rw [map_zero, add_zero]
  have hC (B : F →L[ℝ] F) (hb : ∀ y, B (B y) = -y) : IsComplex (C B) R B := by
    refine ⟨fun _ => rfl, hb, fun w => ?_⟩
    change D (-w.2) + B (D w.1) = B (D w.1 + B (D w.2))
    rw [map_neg, map_add, hb, add_comm]
  exact complex_of_stabilization hL hf hj h he hc hs (hC K h.sq') (he.mono fun _ hi => hC _ hi.sq')

theorem complex (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L))
    (hj : Tendsto j l (𝓝 J)) (hk : Tendsto k l (𝓝 K))
    (h : IsComplex L J K) (he : ∀ᶠ i in l, IsComplex (f i) (j i) (k i)) :
    DeterminantLimit l f (fun i => DetOrientation.complex _ (j i) (k i)) L (DetOrientation.complex L J K) :=
  complex_joint hL hf (jointCL hj) (fun _ => tendsto_applyL hk tendsto_const_nhds) h he

end DeterminantLimit

namespace DetOrientation

theorem IsComplex.segmentAt_op (hL : IsComplex L J K) (hM : IsComplex M J K) (t : I) :
    IsComplex (segmentAt L M t) J K := by
  refine ⟨hL.sq, hL.sq', fun x => ?_⟩
  rw [segmentAt_apply, segmentAt_apply, hL.comm, hM.comm]
  rw [segmentAt, segmentAt, map_add, map_smul, map_smul]

variable [CompleteSpace E] [CompleteSpace F]

/-- Compatibility with transport. -/
theorem pathTransport_complex {g : I → E →L[ℝ] F}
    (hg : Continuous g) (hs : ∀ t, (g t).IsFredholm)
    {a : I → E →L[ℝ] E} {b : I → F →L[ℝ] F} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t, IsComplex (g t) (a t) (b t)) :
    pathTransport g (complex _ (a 0) (b 0)) = complex _ (a 1) (b 1) :=
  SignBundle.ContinuousSection.along (fun t => DeterminantLimit.complex (hs t) (hg.tendsto _) (ha.tendsto _) (hb.tendsto _)
    (h t) (.of_forall h)) doriCoherent

/-- For segments (and thus compact perturbations), under fixed
complex structures. -/
theorem segmentTransport_complex (hs : ∀ t, (segmentAt L M t).IsFredholm)
    (hL : IsComplex L J K) (hM : IsComplex M J K) :
    segmentTransport L M (complex L J K) = complex M J K := by
  have e := pathTransport_complex (mixI_continuous ..) hs continuous_const continuous_const
    (hL.segmentAt_op hM)
  rwa [pathTransport_eq_segmentTransport (segmentAt_straight L M), mixI_zero, mixI_one] at e

end DetOrientation

end Yamabe.Fredholm

end

end OAI
