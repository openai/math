module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Axis
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.DeriveFintype

/-!
# Passive pages for calibration

`C : Canvas` bundles size parameters. The finite type of all axes is
`C.I`. Sides are indexing the two realizations (`false` = first).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

/-- Dimension parameters of a page. -/
structure Canvas where
  /-- Matrix size -/
  d : ℕ
  /-- Number of tags after zero -/
  m : ℕ
  /-- Amplification: number of masks on each side -/
  amp : ℕ

namespace Canvas

variable (C : Canvas)

/-- Matrix axes of one side. -/
abbrev Ax := Axis C.d

/-- Matrix axes, both sides. -/
abbrev Out := Bool × C.Ax

/-- Slots for probes (0-based). -/
abbrev Tags := Fin (C.m + 1)

/-- Scratch block shape for parallel gates. -/
abbrev Work := C.Out × C.Tags

/-- Axes, disjoint union of all the blocks.

* `src`: initial matrix axes for the two realizations;
* `dst`: period outputs;
* tags and masks;
* scratch.
-/
inductive I where
  | src (o : C.Out)
  | dst (o : C.Out)
  | tag (k : C.Tags)
  | mask (i : Fin C.amp) (o : C.Out)
  | auxIn (k : C.Tags)
  | auxTag (k : C.Tags)
  | work1 (w : C.Work)
  | work2 (o : C.Out)
  deriving DecidableEq, Fintype

/-- Side for each page axis. Determines the physical word length. -/
@[simp]
abbrev side : C.I → Bool
  | .src o | .dst o | .mask _ o | .work2 o => o.1
  | .tag _ | .auxIn _ | .auxTag _ => false
  | .work1 w => w.1.1

/-- Matrix axes of one side into the both-sides block. -/
def out (b : Bool) : C.Ax ↪ C.Out := ⟨Prod.mk b, by simp [Function.Injective]⟩

@[simp]
theorem out_apply (b : Bool) (a : C.Ax) : C.out b a = (b, a) := rfl

/-! Constructor embeddings. -/

def src : C.Out ↪ C.I :=
  ⟨I.src, by simp [Function.Injective]⟩

@[simp]
theorem src_apply (x : C.Out) : C.src x = .src x := rfl

def dst : C.Out ↪ C.I :=
  ⟨I.dst, by simp [Function.Injective]⟩

@[simp]
theorem dst_apply (x : C.Out) : C.dst x = .dst x := rfl

def tag : C.Tags ↪ C.I :=
  ⟨I.tag, by simp [Function.Injective]⟩

@[simp]
theorem tag_apply (x : C.Tags) : C.tag x = .tag x := rfl

def mask (i : Fin C.amp) : C.Out ↪ C.I :=
  ⟨I.mask i, by simp [Function.Injective]⟩

@[simp]
theorem mask_apply (i : Fin C.amp) (x : C.Out) : C.mask i x = .mask i x := rfl

def auxIn : C.Tags ↪ C.I :=
  ⟨I.auxIn, by simp [Function.Injective]⟩

@[simp]
theorem auxIn_apply (x : C.Tags) : C.auxIn x = .auxIn x := rfl

def auxTag : C.Tags ↪ C.I :=
  ⟨I.auxTag, by simp [Function.Injective]⟩

@[simp]
theorem auxTag_apply (x : C.Tags) : C.auxTag x = .auxTag x := rfl

def work1 : C.Work ↪ C.I :=
  ⟨I.work1, by simp [Function.Injective]⟩

@[simp]
theorem work1_apply (x : C.Work) : C.work1 x = .work1 x := rfl

def work2 : C.Out ↪ C.I :=
  ⟨I.work2, by simp [Function.Injective]⟩

@[simp]
theorem work2_apply (x : C.Out) : C.work2 x = .work2 x := rfl

end Canvas

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
