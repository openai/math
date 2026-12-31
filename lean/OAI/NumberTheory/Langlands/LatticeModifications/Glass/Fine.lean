module

public import OAI.Combinatorics.Langlands.GapSup
public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel

/-!
# Join-subadditive costs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass


open Depths
open scoped Ac
set_option autoImplicit false

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]

/-- A charge (usually: gap to a destination). Control on one interval of heights only. -/
structure Fine (X : C) (h : ℝ) where
  loss : Sb X → ℝ
  tax : ℝ
  nonneg : 0 ≤ tax
  free : loss ⊥ ≤ 0
  gap {x y} : Killed h x.obj → Killed h y.obj → loss x ≤ loss y + tax * gap x y
  pair {x y} : Killed h x.obj → Killed h y.obj → loss (x ⊔ y) ≤ loss x + loss y

namespace Fine

open Combinatorics.Langlands

variable {X : C} {h : ℝ} (f : Fine X h)

lemma mono {x y : Sb X} (hy : Killed h y.obj) (xy : x ≤ y) :
    f.loss x ≤ f.loss y := by
  simpa [gap_eq_zero.mpr xy] using f.gap (killed_cut_mono hy xy) hy

def sink (h) (x : Sb X) : Fine X h where
  tax := 1
  nonneg := zero_le_one
  loss y := Langlands.gap y x
  free := (gap_eq_zero.mpr bot_le).le
  gap {y z} _ _ := by rw [one_mul, add_comm]; exact gap_triangle ..
  pair {y z} _ _ := gap_sup₂_left ..

variable {ι : Type*} (a : ι → Sb X)

omit [Measured C] in
lemma stopped (s : Finset ι) (ha : ∀ i ∈ s, Killed h (a i).obj) :
    Killed h (s.sup a).obj := by
  simpa only [killed_cut_iff, Finset.sup_le_iff] using ha

lemma budget (s : Finset ι) (ha : ∀ i ∈ s, Killed h (a i).obj)
    {p : ℝ} (hp : ∀ i ∈ s, f.loss (a i) ≤ p) :
    f.loss (s.sup a) ≤ s.card * p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using f.free
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at ha hp
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]
    exact (f.pair ha.1 (stopped _ _ ha.2)).trans (add_le_add hp.1 (ih ha.2 hp.2))

end Fine

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
