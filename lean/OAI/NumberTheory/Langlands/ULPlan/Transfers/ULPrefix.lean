module

public import OAI.NumberTheory.Langlands.DepthUL
import OAI.NumberTheory.Langlands.ULPlan.ULSub
import OAI.NumberTheory.Langlands.Length.H
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Transfer of prefix length
-/

public section

namespace OAI.NumberTheory.Langlands.ULPlan.Transfers

open Depths Filter
open scoped Ac Topology
universe u v

variable [Serre.Available.{max u v}]
variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
    [∀ i, Depths (C i)] {P : ULPlan U C} [Depths P.cat]
    {ℓ : ∀ i, Length (C i) ℝ} {L : Length P.cat ℝ}
    (H : P.Transfers ℓ L) (D' : P.PreservesDepth)

include H D'

theorem h (X : P.cat) (t : ℝ) :
    Tendsto (fun i => (ℓ i).h (X.rep i) t) U.f (𝓝 (L.h X t)) := by
  change Tendsto _ _ (𝓝 (L (D t X).quot))
  rw [← D'.sub_D, ← L.iso (P.literalQuoIso ..)]
  exact H (P.literalQuo X _)

theorem h_sub (X : P.cat) (s : ∀ i, Sb (X.rep i)) (t : ℝ) :
    Tendsto (fun i => (ℓ i).h (s i).obj t) U.f (𝓝 (L.h (P.sub X s).obj t)) := by
  rw [← L.h_iso (P.literalSubIso X s)]
  exact H.h D' (P.literalSub X s) t

theorem h_quot (X : P.cat) (s : ∀ i, Sb (X.rep i)) (t : ℝ) :
    Tendsto (fun i => (ℓ i).h (s i).quot t) U.f (𝓝 (L.h (P.sub X s).quot t)) := by
  rw [← L.h_iso (P.literalQuoIso X s)]
  exact H.h D' (P.literalQuo X s) t

theorem h_image_quot (X Y : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i))
    (s : ∀ i, Sb (Y.rep i)) (t : ℝ) :
    Tendsto (fun i => (ℓ i).h (f i ≫ₐ (s i).proj).range.obj t) U.f
      (𝓝 (L.h (P.map X Y f ≫ₐ (P.sub Y s).proj).range.obj t)) := by
  rw [← L.h_iso (Mor.quotKerIsoRange _), Mor.ker_seq, Sb.ker_proj, ← P.sub_pull]
  refine (H.h_quot D' _ _ t).congr fun i => ?_
  rw [← (ℓ i).h_iso (Mor.quotKerIsoRange _), Mor.ker_seq, Sb.ker_proj]

end OAI.NumberTheory.Langlands.ULPlan.Transfers
