module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run.PostClock
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.PenForms
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Grip
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Canvas.Sides
import Mathlib.Algebra.Group.Pi.Units

/-!
# Dummy readings on masks

Dummies use only fresh coordinates: one copy of the mask on some side,
plus tags. Their evaluation can realize arbitrary tag coefficients
in the stamp ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open OpMat PageMatrix

/-- A mask area, one side. -/
def Canvas.veil (C : Canvas) (b : Bool) (n : Fin C.amp) : C.Ax ↪ C.I :=
  (C.out b).trans (C.mask n)

variable {R : Type} [Ring R]

namespace Run

open ArithmeticGeometry.Langlands

variable (r : Run) (M : ℕ → Type)

abbrev Tincture (b : Bool) := ∀ i, M i → (r.P.sheet b).O
abbrev Mime := r.C.Tags → r.Stamp M false false

variable {r M} {b : Bool}

def Solo (v : r.C.Ax → r.Tincture M b) : Prop :=
  ∃ k, ∀ i a, IsUnit (v k i a)

/-- The mask-only reading. -/
def masked (v : r.C.Ax → r.Tincture M b) (n : Fin r.C.amp) : r.kit.Pen r.C.side M b :=
  r.kit.block r.C.side (r.C.veil b n) (fun k => r.kit.coef b (v k))

theorem masked_apply (v : r.C.Ax → r.Tincture M b) (n) (i a) (x : r.Page i) :
    masked v n i a x = ∑ k, Word.mk _ (v k i a) * x (.mask n (b, k)) :=
  r.kit.block_apply ..

/-- With tags. -/
def dummy (v : r.C.Ax → r.Tincture M b) (n : Fin r.C.amp) (g : r.Mime M) :
    r.kit.Pen r.C.side M b :=
  masked v n - r.kit.block r.C.side r.C.tag (fun j => r.kit.dye b false (g j))

set_option backward.isDefEq.respectTransparency.types false in
theorem dummy_apply (v : r.C.Ax → r.Tincture M b) (n) (g : r.Mime M) (i a) (x : r.Page i) :
    dummy v n g i a x =
    masked v n i a x - ∑ j, r.kit.dye b false (g j) i a (x (.tag j)) := by
  rw [dummy, Post.sub_apply, Kit.block_apply]
  rfl

variable {v : r.C.Ax → r.Tincture M b}

theorem Solo.mask_grips (h : Solo v) (n) :
    ∃ k, Grips (.mask n (b, k) : r.C.I) (masked v n) := by
  obtain ⟨k, hu⟩ := h
  refine ⟨k, v k, hu, fun i a x y hxy => ?_⟩
  rw [masked_apply, masked_apply, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · exact (mul_sub ..).symm
  · intro l _ hne
    rw [hxy (.mask n (b, l)) (by simp [hne]), sub_self]

theorem Solo.dummy_grips (h : Solo v) (n) (g : r.Mime M) :
    ∃ k, Grips (.mask n (b, k) : r.C.I) (dummy v n g) := by
  obtain ⟨k, hk⟩ := h.mask_grips n
  refine ⟨k, hk.sub ?_⟩
  intro i a x y hxy
  erw [Kit.block_apply, Kit.block_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hxy (r.C.tag j) (by simp)]

end Run

namespace Postal

open Run

variable {r : Run} {M : ℕ → Type} {b : Bool} (p : Postal r.kit M R)
  (v : r.C.Ax → r.Tincture M b)

def motif : Matrix r.C.Ax Unit R :=
  asCol (p.coeff b ∘ v)

def noteCol (g : r.Mime M) : Matrix r.C.Tags Unit R :=
  asCol (p.ev ∘ g)

theorem col_masked (n) :
    p.col _ (masked v n) = inc (R := R) (r.C.veil b n) * p.motif v :=
  p.col_block ..

theorem col_dummy (n) (g : r.Mime M) :
    p.col _ (dummy v n g) =
    inc (R := R) (r.C.veil b n) * p.motif v - inc (R := R) r.C.tag * p.noteCol g := by
  erw [dummy, map_sub, col_masked, col_block]
  congr 2
  ext
  rw [asCol_apply]
  exact p.ev_dye ..

theorem noteCol_exists (u : Matrix r.C.Tags Unit R) (h : ∀ j k, u j k ∈ p.prints) :
    ∃ g, p.noteCol g = u := by
  obtain ⟨C, rfl⟩ := p.prints_matrix u h
  exact ⟨fun j => C j (), rfl⟩

theorem motif_split (h : Solo v) : CSplit (p.motif v) := by
  obtain ⟨k, hu⟩ := h
  have hv : IsUnit (v k) := Pi.isUnit_iff.mpr fun i => Pi.isUnit_iff.mpr (hu i)
  apply CSplit.of_mul (x := prj (R := R) (cell k))
  have eq : prj (R := R) (cell k) * p.motif v = knob (p.coeff b (v k)) := by
    ext
    rw [prj_cell_mul, knob_apply]
    rfl
  rw [eq]
  exact .of_isUnit ((hv.map _).map _)

end Postal

namespace Run

variable (r : Run) (M : ℕ → Type)

/-- The unvarying coordinate choice of mask. -/
def strike (b : Bool) (k : r.C.Ax) : r.C.Ax → r.Tincture M b :=
  fun j => if j = k then 1 else 0

theorem solo_strike (b k) : Solo (r.strike M b k) :=
  ⟨k, fun _ _ => by simp [strike]⟩

end Run

set_option backward.isDefEq.respectTransparency.types false in
theorem Postal.motif_strike {r : Run} {M : ℕ → Type} (p : Postal r.kit M R)
    (b k) : p.motif (r.strike M b k) = inc (cell k) := by
  ext
  simp [Postal.motif, Run.strike, inc, Matrix.one_apply, apply_ite (p.coeff b)]

/-- The single-tag choice of stamp coefficients. -/
def Run.tapNote (r : Run) (M : ℕ → Type) (k : r.C.Tags) : r.Mime M :=
  fun j => if j = k then 1 else 0

set_option backward.isDefEq.respectTransparency.types false in
theorem Postal.noteCol_tap {r : Run} {M : ℕ → Type} (p : Postal r.kit M R)
    (k) : p.noteCol (r.tapNote M k) = inc (cell k) := by
  ext
  simp [Postal.noteCol, Run.tapNote, inc, Matrix.one_apply, apply_ite p.ev, p.ev_one]

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
