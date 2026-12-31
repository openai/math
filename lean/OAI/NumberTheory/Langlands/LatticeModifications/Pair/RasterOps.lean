module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Raster
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Raster computations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {C : TriCat.{0}} {E : Ac.{0}}
variable {X : C} {a : ℝ}

namespace sumAF

variable {I : Type} [Finite I]

def singleton (F : I → AF C.ac E) [Subsingleton I] (i : I) :
    AI (sumAF F) (F i) where
  app _ := bipro.singleton _ i
  natural _ := bipro.map_proj _ i

theorem zero_iff {Y : I → E} : IsZeroA (bipro Y) ↔ ∀ i, IsZeroA (Y i) := by
  constructor
  · intro h i
    simpa [IsZeroA] using congrArg (fun f => bipro.incl Y i ≫ₐ f ≫ₐ bipro.proj Y i) h
  · intro h
    have e : (fun i => aid (Y i)) = fun _ => 0 := funext h
    simpa [IsZeroA] using congrArg bipro.map e

variable {F : I → AF C.ac E}

theorem above : Above (sumAF F) a X ↔ ∀ i, Above (F i) a X :=
  ⟨fun h i j r => zero_iff.mp (h j r) i, fun h j r => zero_iff.mpr fun i => h i j r⟩

theorem below : Below (sumAF F) a X ↔ ∀ i, Below (F i) a X :=
  ⟨fun h i j r => zero_iff.mp (h j r) i, fun h j r => zero_iff.mpr fun i => h i j r⟩

theorem cohom [Abel E] (h : ∀ i, (F i).Cohom) : (sumAF F).Cohom :=
  fun _ _ _ _ _ t => (bipro.exact_map_iff _ _).mpr fun i => h i t

end sumAF

namespace Raster

open Panel

variable {ι : Type} [Finite ι] {d : ι → ℕ} {p : Panel d}
  (r : Raster p C E)

def atom (b) (x) : AI ((r.screen b).view (Label.atom x)) (r.view x) :=
  sumAF.singleton (fun _ : Unit => r.view x) ()

variable (b : Budget)

theorem above (l) :
    Above ((r.screen b).view l) a X ↔ ∀ i, Above (r.view (entry b l i)) a X :=
  sumAF.above

theorem below (l) :
    Below ((r.screen b).view l) a X ↔ ∀ i, Below (r.view (entry b l i)) a X :=
  sumAF.below

theorem pos (X : C.ac) : (r.screen b).grid.Pos X ↔ r.Pos X := by
  constructor
  · intro h x
    obtain ⟨ha,hb⟩ := h (Label.atom x)
    exact ⟨(r.above b _).mp ha (), (r.below b _).mp hb ()⟩
  · intro h i
    rw [above, below]
    exact ⟨fun _ => (h _).1, fun _ => (h _).2⟩

theorem cohom [Abel E] (h : ∀ x, (r.view x).Cohom) (l) :
    ((r.screen b).view l).Cohom :=
  sumAF.cohom fun _ => h _

variable [Abel E] [Measured E]

theorem length (X : C.ac) (l) : len E ((r.screen b).view l X) =
    p.cost b (fun x => len E (r.view x X)) l := by
  let := Fintype.ofFinite (Index b l)
  rw [Panel.cost, finsum_eq_sum_of_fintype]
  exact (len E).apply_bipro _

theorem span {l i} (X : C.ac) (h : (p.format b).span l i) :
    len E ((r.screen b).view i X) ≤
      (l.map (fun j => len E ((r.screen b).view j X))).sum := by
  simp_rw [length]
  exact h _ fun _ => (len E).nonneg _

end Raster

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
