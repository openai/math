module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.PrimeCycle
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Multiplicity

/-!
# Cutting cycles to finite schemes

Existence of good multisections for projective varieties; and a geometric
trace lemma comparing the resulting sums of lengths. This is useful in
cycle class theory for reducing normalizations to the 0-dimensional case
and handling proper pushforward.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

open AlgebraicGeometry CategoryTheory
open SFT Scheme.IdealSheafData

variable {k : Type} [Field k] {X : SchFT k}

/-- A cut as in the K-class multi-difference formula
(`PrimeFieldLaw.multi`). -/
structure MultiCut (x : X.X) (L : X.X.Line) (n : ℕ) where
  height : Order.height x = n
  s : Fin n → X.X.Raw
  reg : ∀ j, L.Reg (s j)
  I : X.X.IdealSheafData
  stalk : ∀ y, I.stalk y =
    (pointIdeal x).stalk y ⊔ Ideal.span (Set.range fun j => s j y)
  closed : ∀ y ∈ I.support, IsClosed ({y} : Set X.X)
  regular : ∀ y ∈ I.support, IsRegularLocalRing (X.X.Os y ⧸ (pointIdeal x).stalk y)

namespace MultiCut

variable {x : X.X} {L : X.X.Line} {n : ℕ} (c : MultiCut x L n)

lemma maximal {y} (hy : y ∈ c.I.support) : Maximal (· ∈ c.I.support) y :=
  ⟨hy, fun z hz h => (Specializes.mem_closed (s := {z}) h (c.closed z hz) rfl : y = z).ge⟩

lemma finite : (c.I.support : Set X.X).Finite :=
  (finite_maximal_points _).subset fun _ => c.maximal

def points : Finset X.X := c.finite.toFinset

@[simp] lemma mem_points (y : X.X) : y ∈ c.points ↔ y ∈ c.I.support :=
  c.finite.mem_toFinset

/-- Degree of the cut, over algebraically closed fields. -/
def degree : ℕ :=
  ∑ y ∈ c.points, (c.I.colength y).toNat

lemma finite_length (y : X.X) : c.I.colength y < ⊤ :=
  colength_lt_top_of_forall fun hy => colength_lt_top (c.maximal hy)

lemma length_pos {y : X.X} (hy : y ∈ c.I.support) : 0 < (c.I.colength y).toNat :=
  ENat.toNat_pos (colength_pos.mpr hy).ne' (c.finite_length y).ne

lemma degree_pos (h : (c.I.support : Set X.X).Nonempty) : 0 < c.degree :=
  Finset.sum_pos (fun _ hy => c.length_pos ((c.mem_points _).mp hy))
    (c.finite.toFinset_nonempty.mpr h)

lemma coeff {D : ℕ} {y} (hd : Order.coheight y = D) :
    (X.fundamental D c.I).coeff y = (c.I.colength y).toNat := by
  rw [fundamental_coeff]
  split
  · rfl
  rename_i hn
  have : c.I.colength y = 0 := colength_eq_zero.mpr (fun h => hn ⟨hd, c.maximal h⟩)
  simp [this]

lemma below {y} (hy : y ∈ c.I.support) : y ≤ x := by
  have h : y ∈ (pointIdeal x).support := by
    rw [mem_support_iff_stalk_le] at *
    rw [c.stalk, sup_le_iff] at hy
    exact hy.1
  rw [support_pointIdeal] at h
  exact specializes_iff_mem_closure.mpr h

lemma coeff_sum (D : ℕ)
    (hpure : ∀ y, y ≤ x → IsClosed ({y} : Set X.X) → Order.coheight y = D) :
    ∑ p ∈ (cycleCoords X D (X.fundamental D c.I)).support,
        (X.fundamental D c.I).coeff p.val = (c.degree : ℤ) := by
  rw [degree, Nat.cast_sum]
  apply Finset.sum_bij (fun p _ => p.val)
  · intro p hp
    have := Finsupp.mem_support_iff.mp hp
    exact (c.mem_points _).mpr <| Cycles.support_le.mp (support_fundamental ..) _ this
  · exact fun _ _ _ _ => Subtype.ext
  · intro y hy
    rw [mem_points] at hy
    have hd := hpure _ (c.below hy) (c.closed _ hy)
    refine ⟨⟨y, hd⟩, Finsupp.mem_support_iff.mpr ?_, rfl⟩
    rw [cycleCoords_apply, c.coeff hd]
    exact_mod_cast (c.length_pos hy).ne'
  · exact fun p _ => c.coeff p.property

open K0 in
lemma formula (law : PrimeFieldLaw X) :
    ((difference L : _ → _)^[n]) (prime x) = K0.closed c.I :=
  law.multi _ _ _ _ c.reg _ c.stalk c.height c.closed c.regular

end MultiCut

/-- Geometric input on cutting to points. The second result compares
degrees across a generically finite map (no separability needed). -/
class Cutting : Prop where
  section_exists {k : Type} [Field k] [IsAlgClosed k] {X : SchFT k}
      (hp : IsProper X.π) {x : X.X} {L : X.X.Line} (ha : L.IsVeryAmple X.π)
      {n : ℕ} (hx : Order.height x = n) {U : X.X.Opens} (hu : x ∈ U) :
    ∃ c : MultiCut x L n, (c.I.support : Set X.X) ⊆ U ∧
      (c.I.support : Set X.X).Nonempty ∧ IsReduced c.I.subscheme
  scaled {k : Type} [Field k] [IsAlgClosed k] {X Y : SchFT k}
      (hp : IsProper X.π) (hq : IsProper Y.π) (f : X ⟶ Y)
      {x : X.X} {L : Y.X.Line} (ha : L.IsVeryAmple Y.π)
      {n : ℕ} (hx : Order.height x = n) (hy : Order.height (f.hom x) = n) :
    ∃ (c : MultiCut x (f.hom.lineMap L) n) (d : MultiCut (f.hom x) L n),
      0 < c.degree ∧ 0 < d.degree ∧ c.degree = d.degree * f.hom.residueDegree x

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
