module

public import OAI.NumberTheory.Langlands.LocalWeil.Degree
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sharp.Witness.Blunt
import OAI.NumberTheory.Langlands.PadicIndices
import OAI.NumberTheory.Langlands.WeightMonodromy.Sharp.Phase
import OAI.NumberTheory.Langlands.WeightMonodromy.Sharp.Phase.Cyclic

/-!
# Sharpness in reconstruction
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open Sharp

theorem sharpness (n : ℕ) (hn : 0 < n) :
    Witness (AlgClosure ℚ_[3]) (LocalWeil ℚ_[3]) n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨m, h⟩ := exists_modulus n hn
  obtain ⟨r, hr⟩ := phase h (resCard_padic 3) (by simp)
  exact r.sharp h hr

end OAI.NumberTheory.Langlands.WeightMonodromy
