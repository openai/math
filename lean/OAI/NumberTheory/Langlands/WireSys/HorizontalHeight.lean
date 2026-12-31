module

public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.WireSys.Translate
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.HilbRepDefs
public import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
# The height space at a horizontal category

The height space for a horizontal category, completed or not, is taken
as a closed subspace of the ambient height space. The choices of height
spaces and actions do not involve any level witnesses.

Actions are normalized and on the **left** (i.e., inverse of the right
action U in Paper 2).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open ArithmeticIntersections ED

variable {R : Arith} [R.NeutralTensor]

namespace Sub

variable (U : R.wires.Sub) (s : Scalar R) (close : Bool)

/-- Scalars on the horizontal arithmetic via constants. -/
def scalar : Scalar (U.horiz close).R :=
  fun a => (U.horiz close).F.mapUnit (s a)

variable [Division]

/-- Horizontal height space. -/
def height : Submodule ℂ s.H :=
  (Submodule.span ℂ { v | ∃ (d : Type) (_ : Fintype d)
      (A : Diagram d (U.horiz close).R.B) (x : d → ℂ),
      (U.scalar s close).Horizontal A ∧
      s.vec (A.post (U.horiz close).realize.bundleAF) x = v }).topologicalClosure

lemma isClosed_height : IsClosed (U.height s close : Set s.H) :=
  Submodule.isClosed_topologicalClosure _

instance : CompleteSpace (U.height s close) := (U.isClosed_height s close).completeSpace_coe

variable {d : Type} [Fintype d]

open Classical in
/-- Vector of a marked family. -/
def hvec (A : Diagram d (U.horiz close).R.B) : (d → ℂ) →ₗ[ℂ] U.height s close :=
  if h : (U.scalar s close).Horizontal A then
    (s.vec (A.post (U.horiz close).realize.bundleAF)).codRestrict _ (by
      intro x
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨d, inferInstance, A, x, h, rfl⟩))
  else 0

lemma coe_hvec {A : Diagram d (U.horiz close).R.B}
    (h : (U.scalar s close).Horizontal A) (x : d → ℂ) :
    (U.hvec s close A x : s.H) = s.vec (A.post (U.horiz close).realize.bundleAF) x := by
  rw [hvec, dite_eq_left h]
  rfl

end Sub

/-- Unitary action data on a Hilbert space, for packaging as a HilbRep. -/
structure UAct (G : Type) [Group G] [TopologicalSpace G]
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  ρ : G →* V →L[ℂ] V
  continuous_ρ (v : V) : Continuous (fun g => ρ g v)
  unitary (g : G) (v : V) : ‖ρ g v‖ = ‖v‖

variable {G : Type} [Group G] [TopologicalSpace G]

namespace UAct

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

instance : Inhabited (UAct G V) :=
  ⟨⟨1, fun v => continuous_const (y := v), fun _ _ => rfl⟩⟩

open Classical in
/-- Choose an action if available. -/
def pick (P : UAct G V → Prop) : UAct G V :=
  if h : ∃ a, P a then h.choose else default

lemma pick_spec {P : UAct G V → Prop} (h : ∃ a, P a) : P (pick P) := by
  rw [pick, dite_eq_left h]
  exact h.choose_spec

abbrev rep [CompleteSpace V] (a : UAct G V) : HilbRep G where
  V := V
  ρ := a.ρ
  continuous_ρ := a.continuous_ρ

end UAct

namespace SubRightAct

variable [Division] (D : R.wires.SubRightAct (TimeGroup G))
variable (s : Scalar R) (close : Bool)

/-- Specification of the representation on generating vectors. -/
def HeightAction (a : UAct (TimeGroup G) (D.sub.height s close)) : Prop :=
  ∀ ⦃d : Type⦄ [Fintype d] ⦃A : Diagram d (D.sub.horiz close).R.B⦄,
    (D.sub.scalar s close).Horizontal A → ∀ x z,
      D.sub.hvec s close (A.post (D.translate close z).bundleAF) x =
        (Real.sqrt (TimeGroup.scale z) : ℂ) • a.ρ z⁻¹ (D.sub.hvec s close A x)

def heightAct : UAct (TimeGroup G) (D.sub.height s close) :=
  UAct.pick (D.HeightAction s close)

/-- Representation on the horizontal height space. -/
abbrev heightRep : HilbRep (TimeGroup G) :=
  (D.heightAct s close).rep

theorem unitary_heightRep : (D.heightRep s close).Unitary :=
  (D.heightAct s close).unitary

end SubRightAct
end OAI.NumberTheory.Langlands.WireSys
