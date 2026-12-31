module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Close
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Upper

/-!
# Reading one coordinate of a lattice modification

Algebraic primitives for testing through a given depth ideal, used to
define boxes with different depths on different coordinates of a panel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

variable {n : ℕ} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]
variable (s : Step n E) {L M : Coset n E A R}

/-- Lifted input frame change for a chosen vector of coordinate changes. -/
def ink (x : Gauge n E R) (a : s.UpperIdx → A) :=
  x * Gauge.map (algebraMap A R) (s.upper a)

/-- Test a coordinate vector in the pivot frame `x`. -/
structure Plates (z : Rˣ) (x : Gauge n E R) (I : Ideal R)
    (L M : Coset n E A R) (a : s.UpperIdx → A) : Prop where
  pre : Coset.Close I (Coset.mk A x) L
  post : Coset.Close I (Coset.mk A (s.ink x a * s.diag z)) M

/-- Read zero on coordinate `k`. Requires input alignment too. -/
def Raster (z : Rˣ) (x : Gauge n E R) (I : Ideal R)
    (L M : Coset n E A R) (k : s.UpperIdx) :=
  ∃ a, a k = 0 ∧ s.Plates z x I L M a

variable {s} {x y : Gauge n E R} {z : Rˣ} {I J : Ideal R}
  {a : s.UpperIdx → A} {k : s.UpperIdx}

@[simp] lemma ink_zero : s.ink x (0 : s.UpperIdx → A) = x := by
  simp [ink, upper_zero]

lemma ink_add (b) : s.ink x (a + b) = s.ink (s.ink x a) b := by
  simp [ink, upper_add, mul_assoc]

lemma mk_ink : Coset.mk A (s.ink x a) = Coset.mk A x :=
  Coset.mk_mul_map _ _

@[simp] lemma plates_zero :
    s.Plates z x I L M 0 ↔ Coset.Close I (Coset.mk A x) L ∧
      Coset.Close I (Coset.mk A (x * s.diag z)) M :=
  ⟨fun h ↦ ⟨h.pre, by simpa using h.post⟩, fun h ↦ ⟨h.1, by simpa using h.2⟩⟩

lemma plates_add (b) :
    s.Plates z x I L M (a + b) ↔ s.Plates z (s.ink x a) I L M b :=
  ⟨fun h ↦ ⟨by simpa [mk_ink] using h.pre, by simpa [ink_add] using h.post⟩,
    fun h ↦ ⟨by simpa [mk_ink] using h.pre, by simpa [ink_add] using h.post⟩⟩

lemma Plates.add {b : s.UpperIdx → A} (h : s.Plates z (s.ink x a) I L M b) :
    s.Plates z x I L M (a + b) := (plates_add b).mpr h

lemma Plates.sub (h : s.Plates z x I L M a) (b) :
    s.Plates z (s.ink x b) I L M (a - b) :=
  (plates_add (a := b) _).mp (by simpa using h)


lemma Plates.mono (h : s.Plates z x I L M a) (le : I ≤ J) :
    s.Plates z x J L M a := ⟨h.pre.mono le, h.post.mono le⟩

lemma Plates.congr (h : s.Plates z x I L M a) (g : Gauge.Congr I x y) :
    s.Plates z y I L M a :=
  ⟨(Coset.close_mk_of_congr g.symm).trans h.pre,
    (Coset.close_mk_of_congr ((g.symm.mul (.refl ..)).mul (.refl ..))).trans h.post⟩

lemma Plates.raster (h : s.Plates z x I L M a) (hk : a k = 0) :
    s.Raster z x I L M k := ⟨a, hk, h⟩

lemma Raster.pre (h : s.Raster z x I L M k) :
    Coset.Close I (Coset.mk A x) L := by
  obtain ⟨_, _, h⟩ := h
  exact h.pre

lemma Raster.mono (h : s.Raster z x I L M k) (le : I ≤ J) :
    s.Raster z x J L M k := by
  obtain ⟨_, hk, h⟩ := h
  exact ⟨_, hk, h.mono le⟩

lemma Raster.congr (h : s.Raster z x I L M k) (g : Gauge.Congr I x y) :
    s.Raster z y I L M k := by
  obtain ⟨_, hk, h⟩ := h
  exact ⟨_, hk, h.congr g⟩

lemma raster_ink :
    s.Raster z (s.ink x a) I L M k ↔ ∃ b, b k = a k ∧ s.Plates z x I L M b := by
  constructor
  · rintro ⟨b,hk,h⟩; exact ⟨_, by simp [hk], h.add⟩
  · rintro ⟨b,hk,h⟩; exact ⟨_, by simp [hk], h.sub a⟩
