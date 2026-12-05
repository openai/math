module

public import OAI.Yamabe.Sobolev.BilinearMaps
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Manifolds.Bundle.SobolevSections
import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

public noncomputable section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle

open Yamabe.Sobolev

sobDomain X

variable [CompactSpace X] {m : ℕ} [HighOrder m]
  {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {V : VectorBundle X E} {W : VectorBundle X F} {T : VectorBundle X G}

/-- Equivariant bilinear map acts on unbundled Sobolev sections.
The hypothesis is pointwise compatibility with the three bundle frames. -/
theorem SobolevSection.bilin {a : X → E} {b : X → F} (ha : V.SobolevSection m a)
    (hb : W.SobolevSection m b)
    (hV : V.Regular ⊤) (hW : W.Regular ⊤) (hT : T.Regular ⊤)
    (D : E →L[ℝ] F →L[ℝ] G)
    (hD : ∀ x y u v, D (V.frame x y u) (W.frame x y v) = T.frame x y (D u v)) :
    T.SobolevSection m (fun x => D (a x) (b x)) := by
  have h : (V.hom (W.hom T)).SobolevSection m (fun _ => D) := by
    apply SmoothSection.sob _ (hV.hom (hW.hom hT))
    intro x
    have heq (y : X) : ((V.hom (W.hom T)).frame x y).symm D = D := by
      ext u v
      change (T.frame x y).symm (D (V.frame x y u) (W.frame x y v)) = _
      rw [hD, ContinuousLinearEquiv.symm_apply_apply]
    simp only [SmoothSectionAt, SmoothSectionWithin, heq]
    exact smoothWithin_const
  exact (h.clm_apply ha hV (hW.hom hT)).clm_apply hb hW hT

theorem SobolevSection.smul {f : X → ℝ} {u : X → E} (hf : (1 : VectorBundle X ℝ).SobolevSection m f)
    (hu : V.SobolevSection m u) (hV : V.Regular ⊤) :
    V.SobolevSection m (fun x => f x • u x) := by
  refine hf.bilin hu regular_one hV hV (ContinuousLinearMap.lsmul ℝ ℝ) ?_
  intro x y f' v
  exact (map_smul (V.frame x y) f' v).symm

theorem smulSobolev_apply (hV : V.Regular ⊤) (f : (1 : VectorBundle X ℝ).SobolevSections m)
    (u : V.SobolevSections m) (x : X) :
    V.smulSobolev m f u x = f x • u x := by
  unfold smulSobolev
  rw [HilbertSections.map₂_apply]
  · rfl
  · intro a b
    exact a.property.smul b.property hV

theorem SobolevSection.smulRight {b : X → E →L[ℝ] ℝ} {u : X → F} (hb : V.dual.SobolevSection m b)
    (hu : W.SobolevSection m u) (hV : V.Regular ⊤) (hW : W.Regular ⊤) :
    (V.hom W).SobolevSection m (fun x => (b x).smulRight (u x)) := by
  refine hb.bilin hu (hV.hom regular_one) hW (hV.hom hW) (ContinuousLinearMap.smulRightL ℝ E F) ?_
  intro x y b' u'
  ext z
  exact (map_smul (W.frame x y) (b' ((V.frame x y).symm z)) u').symm

theorem smulRightSobolev_apply (hV : V.Regular ⊤) (hW : W.Regular ⊤)
    (b : V.dual.SobolevSections m) (u : W.SobolevSections m) (x : X) :
    V.smulRightSobolev W m b u x = (b x).smulRight (u x) := by
  unfold smulRightSobolev
  rw [HilbertSections.map₂_apply]
  · rfl
  · intro a b
    exact a.property.smulRight b.property hV hW

theorem applySobolev_apply (hV : V.Regular ⊤) (hW : W.Regular ⊤)
    (a : (V.hom W).SobolevSections m) (u : V.SobolevSections m) (x : X) :
    V.applySobolev W m a u x = a x (u x) := by
  unfold applySobolev
  rw [HilbertSections.map₂_apply]
  · rfl
  · intro a b
    exact a.property.clm_apply b.property hV hW

end Yamabe.Manifolds.Bundle

end

end OAI
