module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.HD
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite

/-!
# Frames for realization systems

Pairs of a Betti ℚ-basis and a de Rham basis. Used to describe the
realization data in coordinates.
-/

@[expose] public section
noncomputable section

open Module AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

variable {k : Type} [Field k]

/-- Frames on cohomology: a choice of both Betti and de Rham basis. -/
@[ext] structure Frames (X : Cell (SchFT k)) (s : k →+* ℂ) (i : ℤ) (n : Type) where
  b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)
  d : Basis n k (X.HD i)

namespace Frames

variable {X : Cell (SchFT k)} {s : k →+* ℂ} {i : ℤ} {n m : Type}
  (r : X.Frames s i n)

/-- The Betti basis in complex cohomology. -/
def bc (j : n) : X.HB (Sp.pt s) ℂ i :=
  X.castB (Sp.pt s) i ℚ ℂ (r.b j)

def bcBasis [HBFinite] : Basis n ℂ (X.HB (Sp.pt s) ℂ i) :=
  X.castBasis (Sp.pt s) i ℚ ℂ r.b

lemma bcBasis_apply [HBFinite] (j : n) : r.bcBasis j = r.bc j :=
  castBasis_apply ..

def reindex (e : n ≃ m) : X.Frames s i m where
  b := r.b.reindex e
  d := r.d.reindex e

@[simp] lemma reindex_b (e : n ≃ m) : (r.reindex e).b = r.b.reindex e := rfl

@[simp] lemma reindex_d (e : n ≃ m) : (r.reindex e).d = r.d.reindex e := rfl

@[simp] lemma reindex_bc (e : n ≃ m) (j : m) :
    (r.reindex e).bc j = r.bc (e.symm j) := by simp [bc]

class Existence : Prop where
  fin {k : Type} [Field k] (X : Cell (SchFT k)) (s : k →+* ℂ) (i : ℤ) :
    ∃ m, Nonempty (X.Frames s i (Fin m))

end Frames

variable [Frames.Existence] (X : Cell (SchFT k)) (s : k →+* ℂ) (i : ℤ)

theorem exists_frames : ∃ m, Nonempty (X.Frames s i (Fin m)) :=
  Frames.Existence.fin X s i

theorem exists_frames_finrank : Nonempty (X.Frames s i (Fin (finrank k (X.HD i)))) := by
  obtain ⟨m, ⟨r⟩⟩ := X.exists_frames s i
  rw [finrank_eq_card_basis r.d, Fintype.card_fin]
  exact ⟨r⟩

/-- Arbitrary frames. -/
def frames : X.Frames s i (Fin (finrank k (X.HD i))) :=
  Classical.choice (X.exists_frames_finrank s i)

namespace Frames

variable {X s i} {n : Type}

/-- Extend a Betti basis to frames. -/
def ofB (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)) : X.Frames s i n where
  b := b
  d :=
    let r := X.frames s i
    r.d.reindex (r.b.indexEquiv b)

section
variable (s)

/-- Extend a de Rham basis to frames. -/
def ofD (d : Basis n k (X.HD i)) : X.Frames s i n where
  b :=
    let r := X.frames s i
    r.b.reindex (r.d.indexEquiv d)
  d := d

end

@[simp]
lemma ofB_b (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)) : (ofB b).b = b := rfl

@[simp]
lemma ofD_d (d : Basis n k (X.HD i)) : (ofD s d).d = d := rfl

end Frames
end OAI.NumberTheory.Transcendence.Cell
