module

public import OAI.Yamabe.Manifolds.Bundle.SobolevFamilies
public import OAI.Yamabe.NormedInstances.Basic
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.Smooth.Operations

namespace OAI

/-!
# Algebraic operations on mixed plots

Convenience lemmas for vector space and continuous linear map operations.
Smooth operations on pairs of fields preserve mixed regularity by
`MixedRegularityWithin.prodMk` and `MixedRegularityWithin.post`.
-/

public section
set_option maxSynthPendingDepth 8

namespace Yamabe
open Manifolds Sobolev
open scoped Yamabe.NormedInstances

sobDomain X
variable {P : Type*} [TopologicalSpace P] [Space P]
variable {n : ℕ∞} {m : ℕ} [HighOrder m]
variable {s : Set P} {p : P} {x : X}

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Sobolev.MixedRegularityWithin

section
variable {u v : P → X → E}

theorem add (hu : MixedRegularityWithin n m u s p x) (hv : MixedRegularityWithin n m v s p x) :
    MixedRegularityWithin n m (fun q y => u q y + v q y) s p x :=
  (hu.prodMk hv).post (smoothAt_id.fst.add smoothAt_id.snd)

theorem sub (hu : MixedRegularityWithin n m u s p x) (hv : MixedRegularityWithin n m v s p x) :
    MixedRegularityWithin n m (fun q y => u q y - v q y) s p x :=
  (hu.prodMk hv).post (smoothAt_id.fst.sub smoothAt_id.snd)

theorem neg (hu : MixedRegularityWithin n m u s p x) :
    MixedRegularityWithin n m (fun q y => -u q y) s p x :=
  hu.post smoothAt_id.neg

theorem clm (hu : MixedRegularityWithin n m u s p x) (L : E →L[ℝ] F) :
    MixedRegularityWithin n m (fun q y => L (u q y)) s p x :=
  hu.post (smoothAt_id.clm L)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {a b : P → X → A}

theorem mul (ha : MixedRegularityWithin n m a s p x) (hb : MixedRegularityWithin n m b s p x) :
    MixedRegularityWithin n m (fun q y => a q y * b q y) s p x :=
  (ha.prodMk hb).post (smoothAt_id.fst.mul smoothAt_id.snd)

variable [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E]

theorem smul (ha : MixedRegularityWithin n m a s p x) (hu : MixedRegularityWithin n m u s p x) :
    MixedRegularityWithin n m (fun q y => a q y • u q y) s p x :=
  (ha.prodMk hu).post (smoothAt_id.fst.smul smoothAt_id.snd)

theorem const_smul (c : A) (hu : MixedRegularityWithin n m u s p x) :
    MixedRegularityWithin n m (fun q y => c • u q y) s p x :=
  MixedRegularityWithin.const.smul hu

end

variable {f : P → X → E →L[ℝ] F}

theorem clm_apply {u : P → X → E} (hf : MixedRegularityWithin n m f s p x)
    (hu : MixedRegularityWithin n m u s p x) :
    MixedRegularityWithin n m (fun q y => f q y (u q y)) s p x :=
  (hf.prodMk hu).post (smoothAt_id.fst.clm_apply smoothAt_id.snd)

theorem clm_prod {g : P → X → E →L[ℝ] G}
    (hf : MixedRegularityWithin n m f s p x) (hg : MixedRegularityWithin n m g s p x) :
    MixedRegularityWithin n m (fun q y => (f q y).prod (g q y)) s p x :=
  (hf.prodMk hg).post (smoothAt_id.fst.clm_prod smoothAt_id.snd)

theorem clm_flip {g : P → X → E →L[ℝ] F →L[ℝ] G} (hg : MixedRegularityWithin n m g s p x) :
    MixedRegularityWithin n m (fun q y => (g q y).flip) s p x :=
  hg.post smoothAt_id.clm_flip

end Sobolev.MixedRegularityWithin

namespace Manifolds.Bundle.MixedSectionWithin

variable {b : VectorBundle X E} {c : VectorBundle X F} {d : VectorBundle X G}

theorem const_smul {u : P → X → E} (a : ℝ) (hu : b.MixedSectionWithin n m u s p x) :
    b.MixedSectionWithin n m (fun q y => a • u q y) s p x :=
  hu.smul MixedRegularityWithin.const

theorem clm_prod {f : P → X → E →L[ℝ] F} {g : P → X → E →L[ℝ] G}
    (hf : (b.hom c).MixedSectionWithin n m f s p x) (hg : (b.hom d).MixedSectionWithin n m g s p x) :
    (b.hom (c.sum d)).MixedSectionWithin n m (fun q y => (f q y).prod (g q y)) s p x :=
  hf.localFrame.clm_prod hg.localFrame

theorem clm_flip {g : P → X → E →L[ℝ] F →L[ℝ] G}
    (hg : (b.hom (c.hom d)).MixedSectionWithin n m g s p x) :
    (c.hom (b.hom d)).MixedSectionWithin n m (fun q y => (g q y).flip) s p x :=
  hg.localFrame.clm_flip

end Manifolds.Bundle.MixedSectionWithin
end Yamabe

end

end OAI
