module

public import OAI.NumberTheory.Langlands.RelA

/-!
# Decompositions on a fixed object

A `Split X ι` is a Boolean algebra of projections indexed by sets in `ι`.
This lets us group blocks in multiple ways without ever changing the total object;
in particular no biproduct reindexing is needed for merges of labels.
Applications will generally have `[Finite ι]`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {ι κ μ : Type*} {X Y Z : C}

/-- An internal decomposition of a fixed object. -/
structure Split (X : C) (ι : Type*) where
  proj : Set ι → Mor X X
  proj_univ : proj Set.univ = aid X
  proj_empty : proj ∅ = 0
  proj_seq (s t : Set ι) : proj s ≫ₐ proj t = proj (s ∩ t)
  proj_add_compl (s : Set ι) : proj s + proj sᶜ = aid X

namespace Split

attribute [simp] proj_univ proj_empty proj_add_compl

@[ext] theorem ext {S S' : Split X ι} (h : ∀ s, S.proj s = S'.proj s) : S = S' := by
  cases S; cases S'
  congr
  exact funext h

/-- Group the blocks by a map on indices. -/
def map (S : Split X ι) (f : ι → κ) : Split X κ where
  proj s := S.proj (f ⁻¹' s)
  proj_univ := S.proj_univ
  proj_empty := S.proj_empty
  proj_seq _ _ := S.proj_seq _ _
  proj_add_compl _ := S.proj_add_compl _

@[simp] theorem proj_map (S : Split X ι) (f : ι → κ) (s : Set κ) :
    (S.map f).proj s = S.proj (f ⁻¹' s) := rfl

@[simp] theorem map_id (S : Split X ι) : S.map id = S := rfl

@[simp] theorem map_map (S : Split X ι) (f : ι → κ) (g : κ → μ) :
    (S.map f).map g = S.map (g ∘ f) := rfl

variable [Abel C]

/-- Summand of a set of blocks. -/
def part (S : Split X ι) (s : Set ι) : Sb X := (S.proj s).range

/-- The individual block. -/
def block (S : Split X ι) (i : ι) : Sb X := S.part {i}

/-- A subobject splits by blocks if it is stable under the projections. -/
def Stable (S : Split X ι) (A : Sb X) : Prop :=
  ∀ (s : Set ι) ⦃x⦄, x ∈ A → S.proj s x ∈ A

theorem Stable.map {S : Split X ι} {A : Sb X} (h : S.Stable A) (f : ι → κ) :
    (S.map f).Stable A := fun s => h (f ⁻¹' s)

end Split

variable [Abel C]

namespace RelA

/-- Compatibility (square) on relations. -/
def Maps {W : C} (R : RelA X Y) (S : RelA Z W) (f : Mor X Z) (g : Mor Y W) : Prop :=
  ∀ ⦃x y⦄, R x y → S (f x) (g y)

/-- A relation splits by blocks. -/
def Blockwise (R : RelA X Y) (S : Split X ι) (T : Split Y ι) : Prop :=
  ∀ s : Set ι, R.Maps R (S.proj s) (T.proj s)

variable {R : RelA X Y} {S : Split X ι} {T : Split Y ι}

theorem Blockwise.map (h : R.Blockwise S T) (f : ι → κ) :
    R.Blockwise (S.map f) (T.map f) := fun s => h (f ⁻¹' s)

theorem Blockwise.flip (h : R.Blockwise S T) : R.flip.Blockwise T S :=
  fun s _ _ hr => h s hr

theorem Blockwise.seq {R' : RelA Y Z} {U : Split Z ι}
    (h : R.Blockwise S T) (h' : R'.Blockwise T U) : (R ≫ᵣ R').Blockwise S U :=
  fun s _ _ ⟨_, hr, hr'⟩ => ⟨_, h s hr, h' s hr'⟩

theorem blockwise_refl (S : Split X ι) : (refl X).Blockwise S S :=
  fun _ _ _ h => congrArg _ h

end RelA

/-- Layout on X. For approximate layouts, control the defect of `pack`. -/
structure Layout (X : C) (ι : Type*) where
  obj : C
  split : Split obj ι
  pack : RelA obj X

namespace Layout

/-- Exact layout. -/
def _root_.OAI.NumberTheory.Langlands.Split.layout (S : Split X ι) : Layout X ι :=
  ⟨X, S, RelA.refl X⟩

/-- Group the blocks by a map on indices. -/
def map (L : Layout X ι) (f : ι → κ) : Layout X κ :=
  ⟨L.obj, L.split.map f, L.pack⟩

@[simp] theorem map_id (L : Layout X ι) : L.map id = L := rfl

@[simp] theorem map_map (L : Layout X ι) (f : ι → κ) (g : κ → μ) :
    (L.map f).map g = L.map (g ∘ f) := rfl

/-- Change the ambient object. -/
def post (L : Layout X ι) (R : RelA X Y) : Layout Y ι :=
  ⟨L.obj, L.split, L.pack ≫ᵣ R⟩

theorem post_map (L : Layout X ι) (R : RelA X Y) (f : ι → κ) :
    (L.map f).post R = (L.post R).map f := rfl

@[simp] theorem post_refl (L : Layout X ι) : L.post (RelA.refl X) = L := by
  simp [post]

@[simp] theorem post_post (L : Layout X ι) (R : RelA X Y) (R' : RelA Y Z) :
    (L.post R).post R' = L.post (R ≫ᵣ R') := by
  simp [post]

end Layout
end OAI.NumberTheory.Langlands

