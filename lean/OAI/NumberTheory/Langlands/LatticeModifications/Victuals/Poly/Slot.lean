module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Coeff
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul

/-!
# Generated slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open AG CategoryTheory Space QC
variable {k : Type} [CommRing k]

structure Slot (X : Space k) where
  idx : Type
  line : Line X
  t : idx → line.sheaf.Sec
  gen : Generates t

namespace Slot

variable {X : Space k} {A : CommAlgCat.{0} k}

def one (X : Space k) : Slot X where
  idx := Unit
  line := Line.one X
  t _ :=
    { eval := fun {A} _ => (1 : A)
      naturality := by
        intro A B x y φ _
        exact map_one φ.hom }
  gen := by
    intro A x
    apply top_unique
    intro r _
    change A at r
    change r ∈ Submodule.span A (Set.range (fun _ : Unit => (1 : A)))
    rw [show r = (r : A) • (1 : A) from (mul_one _).symm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)

variable (L M : Slot X)

def mul : Slot X where
  idx := L.idx × M.idx
  line := L.line.mul M.line
  t i := (L.t i.1).tensor (M.t i.2)
  gen := by
    apply (Line.generates_iff (L := L.line.mul M.line) _).mpr
    intro p
    obtain ⟨i, hi⟩ := L.gen.exists_nonvanishing p
    obtain ⟨j, hj⟩ := M.gen.exists_nonvanishing p
    refine ⟨(i, j), ?_⟩
    rw [Sec.nonvanishing_tensor _ _ M.line.isLine.isBundle]
    exact ⟨hi, hj⟩

abbrev Frame (x : X A) := L.line.Frame x
def row (x : X A) (e : L.Frame x) (i : L.idx) : A := e.coeff ((L.t i).eval x)

lemma row_ne [Nontrivial A] (x : X A) (e : L.Frame x) : ∃ i, L.row x e i ≠ 0 := by
  by_contra! h
  apply (one_ne_zero : (1 : A) ≠ 0)
  refine scalar_unique L.gen x fun i => ?_
  exact e.coeff_injective (by rw [e.coeff_smul, e.coeff_smul, show e.coeff _ = 0 from h i]; simp)

/-- The points have proportional projective coordinates. -/
def Match (x y : X A) : Prop :=
  ∀ (e : L.Frame x) (d : L.Frame y), ∃ a : A, ∀ i, L.row x e i = a * L.row y d i

-- One-sided peeling trick: pick any nonzero factor on left x.
lemma peel (hk : IsField A) (x y : X A) (h : (L.mul M).Match x y) :
    L.Match x y ∧ M.Match x y := by
  let := hk.toField
  have aux (e : L.Frame x) (e' : L.Frame y) (d : M.Frame x) (d' : M.Frame y) :
      ∃ a : A, ∀ i j, L.row x e i * M.row x d j = a * (L.row y e' i * M.row y d' j) := by
    obtain ⟨a, ha⟩ := h (e.mul d) (e'.mul d')
    exact ⟨a, fun i j => ha (i, j)⟩
  constructor
  · intro e e'
    obtain ⟨d⟩ := Line.Frame.nonempty M.line x
    obtain ⟨d'⟩ := Line.Frame.nonempty M.line y
    obtain ⟨a, ha⟩ := aux e e' d d'
    obtain ⟨j, hj⟩ := M.row_ne x d
    refine ⟨a * M.row y d' j / M.row x d j, fun i => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hj, ha]; ac_rfl
  · intro d d'
    obtain ⟨e⟩ := Line.Frame.nonempty L.line x
    obtain ⟨e'⟩ := Line.Frame.nonempty L.line y
    obtain ⟨a, ha⟩ := aux e e' d d'
    obtain ⟨i, hi⟩ := L.row_ne x e
    refine ⟨a * L.row y e' i / L.row x e i, fun j => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hi, mul_comm, ha]; ac_rfl

end Slot

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
