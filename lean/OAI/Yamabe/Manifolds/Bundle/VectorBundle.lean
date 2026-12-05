module

public import OAI.Yamabe.Manifolds.BundleLinearEquivCharts
public import OAI.Yamabe.Manifolds.Bundle.LocalFrames

namespace OAI

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Yamabe.Manifolds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev VectorBundle (X E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Bundle X (E ≃L[ℝ] E)

namespace Bundle

variable {X : Type*}

def hom (P : VectorBundle X E) (Q : VectorBundle X F) : VectorBundle X (E →L[ℝ] F) :=
  ⟨fun x y => (P.frame x y).arrowCongr (Q.frame x y)⟩

@[simp] theorem frame_hom (P : VectorBundle X E) (Q : VectorBundle X F) (x y : X) :
    (P.hom Q).frame x y = (P.frame x y).arrowCongr (Q.frame x y) := rfl

abbrev dual (P : VectorBundle X E) : VectorBundle X (E →L[ℝ] ℝ) := P.hom 1

def sum (P : VectorBundle X E) (Q : VectorBundle X F) : VectorBundle X (E × F) :=
  ⟨fun x y => (P.frame x y).prodCongr (Q.frame x y)⟩

@[simp] theorem frame_sum (P : VectorBundle X E) (Q : VectorBundle X F) (x y : X) :
    (P.sum Q).frame x y = (P.frame x y).prodCongr (Q.frame x y) := rfl

variable [TopologicalSpace X] [Space X]

def SmoothSectionWithin (P : VectorBundle X E) (n : ℕ∞) (f : X → E) (s : Set X) (x : X) : Prop :=
  SmoothWithin n (fun y => (P.frame x y).symm (f y)) s x

def SmoothSectionAt (P : VectorBundle X E) (n : ℕ∞) (f : X → E) (x : X) : Prop :=
    P.SmoothSectionWithin n f univ x

def SmoothSectionOn (P : VectorBundle X E) (n : ℕ∞) (f : X → E) (s : Set X) : Prop :=
    ∀ x ∈ s, P.SmoothSectionWithin n f s x

def SmoothSection (P : VectorBundle X E) (n : ℕ∞) (f : X → E) : Prop := ∀ x, P.SmoothSectionAt n f x

attribute [jet_goal f] SmoothSectionWithin
attribute [jet_abbrev] SmoothSectionAt SmoothSectionOn SmoothSection

end Bundle
end Yamabe.Manifolds

end

end

end OAI
