module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.Fragments
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sockets

/-! Tensoring skylifts. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle Filter Topology
open scoped Ac

set_option autoImplicit false

variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]

namespace Skylift

variable {ν : I → Type} [∀ i, Fintype (ν i)] [∀ i, LinearOrder (ν i)]
variable {X Y : I → C} {A B : D}
variable (s : Skylift h κ X A) (t : Skylift h ν Y B)

abbrev pair :
    Skylift h (fun i => κ i ×ₗ ν i) (fun i => X i ⊗ₒ Y i) (A ⊗ₒ B) :=
  ⟨_,fun i => (s.gr i).tensor (t.gr i), s.p.tensor t.p⟩

section
variable {s t}
lemma Goes.tensor {X' Y' : I → C} {A' B' : D}
    {s' : Skylift h κ X' A'} {t' : Skylift h ν Y' B'} {f g f' g'}
    (a : s.Goes s' f g) (b : t.Goes t' f' g') :
    (s.pair t).Goes (s'.pair t') (fun i => f i ⊗ₐ f' i) (g ⊗ₐ g') := by
  rcases a with ⟨_,a,rfl⟩; rcases b with ⟨_,b,rfl⟩
  exact ⟨_,fun i => maps_tensor (a i) (b i),s.p.map_tensor ..⟩
end

variable [TensorRightExact D]

lemma land_pair (u v) :
    (s.pair t).land (fun i => (u i).tensor (v i)) = (s.land u).tensor (t.land v) := by
  simp only [land,pair,Grading.tensor_grSub,Pivot.cut_tensor]


lemma cell_pair {Λ Ω Ξ : Type} (r : ∀ i, κ i → Λ) (u : ∀ i, ν i → Ω)
    (w : ∀ i, κ i ×ₗ ν i → Ξ) (j k l)
    (hw : ∀ i a b, w i (toLex (a,b)) = l ↔ r i a = j ∧ u i b = k) :
    (s.pair t).cell w l = (s.cell r j).tensor (t.cell u k) := by
  simp only [cell,Split.block,part,pair]
  rw [←Pivot.cut_tensor]
  congr 1; funext i
  exact part_tensor _ _ _ _ _ (hw i)

end Skylift

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
