module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face

/-! # Clearance reaches the cart hubs -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

open Cuisine Tide Supply
variable {F : Face}

/-- Suffices for yearly reach: the cart's bay premium is beaten
even at the aperture. -/
def Reaches (C j : ℚ) (H : F → ℚ) (b : Bay F) :=
  b.bound < ((C+1 : ℝ)*j) * (F.extend H b.hub)

variable {C j r : ℚ} {H : F → ℚ} {b : Bay F} {z : PIT.Qty}

theorem Reaches.open
    (t : Reaches C j H b)
    (p : ∀ i, 0 < H i)
    (c : 0 < C)
    (w : j ∈ Set.Ioc 0 r)
    (m : F.White (z - ((C+1)*r) • F.extend H)) :
    b.Wide z ∧ ∀ i ∈ F, 0 < z i := by
  have u : 0 < C+1 := by positivity
  have l : 0 < (C+1)*r := mul_pos u (lt_of_lt_of_le w.1 w.2)
  have n (i) : 0 ≤ F.extend H i :=
    Face.extend_nonneg (fun k => (p k).le) i
  have e (i) : ((C+1)*r)*F.extend H i ≤ z i :=
    sub_nonneg.mp (m.nonneg i)
  have pos (i) (k : i ∈ F) : 0 < z i := by
    refine lt_of_lt_of_le (mul_pos l ?_) (e i)
    rw [F.extend_apply, dite_eq_left k]
    exact p _
  refine ⟨⟨⟨?_,?_,?_⟩, ?_⟩,pos⟩
  · intro i k
    simpa [F.extend_apply, k] using m.supports i k
  · exact fun i => (mul_nonneg l.le (n i)).trans (e i)
  · intro i k
    obtain ⟨a, p⟩ := m.positive i k
    refine ⟨a, ?_⟩
    exact lt_of_le_of_lt (mul_nonneg l.le (n _)) (sub_pos.mp p)
  · refine lt_of_lt_of_le t ?_
    exact_mod_cast
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w.2 u.le) (n _)).trans (e b.hub)

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
