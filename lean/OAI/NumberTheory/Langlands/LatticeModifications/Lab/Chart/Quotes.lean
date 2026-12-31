module

public import OAI.NumberTheory.Langlands.Fare

/-!
# Equality of fares up to scale

Used for functors preserving a price through faces. No exactness or
morphism data needed for the definitions.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab


variable {ι κ μ : Type} {L : Lab ι} {M : Lab κ} {N : Lab μ} {C D E : TriCat}

namespace Chart

structure Quotes (P : L.Chart C) (Q : M.Chart D) (F : C → D)
    (z : ι → ℂ) (w : κ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  fare (X) : Q.fare w (F X) = r • P.fare z X

theorem Quotes.refl (P : L.Chart C) (z) : P.Quotes P id z z 1 :=
  ⟨one_pos, fun _ => (one_smul ℝ _).symm⟩

variable {P : L.Chart C} {Q : M.Chart D} {R : N.Chart E} {F : C → D} {G : D → E}
  {z : ι → ℂ} {w : κ → ℂ} {v : μ → ℂ} {r s : ℝ}

theorem Quotes.trans (f : P.Quotes Q F z w r) (g : Q.Quotes R G w v s) :
    P.Quotes R (G ∘ F) z v (r * s) :=
  ⟨mul_pos f.pos g.pos, fun X => by
    rw [Function.comp_apply, g.fare, f.fare, mul_comm, mul_smul]⟩

theorem Quotes.mass (f : P.Quotes Q F z w r) (X) :
    (Q.fare w (F X)).m = r * (P.fare z X).m := by rw [f.fare]; rfl

end Chart
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
