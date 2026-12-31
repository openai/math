module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.Jensen.Curve
public import OAI.NumberTheory.Langlands.Jensen.TameDefs
public import OAI.NumberTheory.Langlands.LMSPull
public import OAI.NumberTheory.Langlands.LMS.Embedding
public import OAI.NumberTheory.Langlands.LMS.Convolution

/-!
# Joint family sampling interface

Passing through an embedding of local systems, over a change of row
category. For applications where the target is a scalar model.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Jensen

open BLine Rack

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {C D : Ac} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {S : LMS C} {T : LMS D} {F : RowFun C D}

/-- Copy a generator through the embedding, allowing row isomorphism.
Irrelevant off domain. -/
def graphed (i : S.Embedding (T.pull F)) (U : Set (BLine K)) (g : Gens S K) :
    Gens T K :=
  fun B => {y | ∃ A, ∃ x ∈ g A, ∃ j : (F.row A).Iso B,
    ∀ z, pt z ∈ U → T.act j (i (x z)) = y z}

variable (i : S.Embedding (T.pull F)) {U V : Set (BLine K)} {g h : Gens S K}

theorem mem_graphed {A} {x} (hx : x ∈ g A) :
    (fun z => i (x z)) ∈ graphed i U g (F.row A) :=
  ⟨_, _, hx, .refl _, fun _ _ => T.act_refl _⟩

theorem graphed_mono (s : U ⊆ V) (e : g ≤ h) :
    graphed i V g ≤ graphed i U h := by
  rintro B y ⟨A, x, hx, j, k⟩
  exact ⟨_, _, e _ hx, j, fun z hz => k z (s hz)⟩

class GraphedAPI : Prop where
  preserve {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
      [IsAlgClosed K] [CompleteSpace K]
      {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
      {S : LMS C} {T : LMS D} {F : RowFun C D} (i : S.Embedding (T.pull F))
      {U : Set (BLine K)} {g : Gens S K} :
    T.Convolution → IsOpen U → On S U g →
    (∀ ⦃A x⦄, x ∈ g A → TameOn U x) →
    On T U (graphed i U g)

end OAI.NumberTheory.Langlands.Jensen
