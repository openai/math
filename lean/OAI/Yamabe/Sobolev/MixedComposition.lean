module

public import OAI.Yamabe.Manifolds.Bundle.MixedSections
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Sobolev.MixedBasic
import OAI.Yamabe.Manifolds.Smooth.LinearMaps

namespace OAI

/-! # Mixed Sobolev families: composition of bundle maps -/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe
open Sobolev Manifolds

sobDomain X
variable {P : Type*} [TopologicalSpace P] [Space P]
  {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  {f : P → X → A →L[ℝ] B} {g : P → X → B →L[ℝ] C}
  {n : ℕ∞} {m : ℕ} [HighOrder m] {s : Set P} {p : P} {x : X}

theorem Sobolev.MixedRegularityWithin.clm_comp (hg : MixedRegularityWithin n m g s p x)
    (hf : MixedRegularityWithin n m f s p x) :
    MixedRegularityWithin n m (fun q y => g q y ∘L f q y) s p x :=
  (hg.prodMk hf).post (g := fun v => v.1 ∘L v.2)
    (smoothAt_fst.clm_comp smoothAt_snd)

theorem Manifolds.Bundle.MixedSectionWithin.clm_comp {a : VectorBundle X A}
    {b : VectorBundle X B} {c : VectorBundle X C}
    (hg : (b.hom c).MixedSectionWithin n m g s p x)
    (hf : (a.hom b).MixedSectionWithin n m f s p x) :
    (a.hom c).MixedSectionWithin n m (fun q y => g q y ∘L f q y) s p x := by
  unfold Bundle.MixedSectionWithin at *
  apply (hg.clm_comp hf).congr
  filter_upwards with ⟨q,y⟩
  ext v
  change (c.frame x y).symm (g q y (f q y (a.frame x y v))) =
    (c.frame x y).symm (g q y (b.frame x y ((b.frame x y).symm (f q y (a.frame x y v)))))
  rw [ContinuousLinearEquiv.apply_symm_apply]

end Yamabe

end

end OAI
