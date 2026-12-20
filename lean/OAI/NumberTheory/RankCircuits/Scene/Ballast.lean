module

public import OAI.NumberTheory.RankCircuits.Scene
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Adding ballast
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Scene

abbrev WeightSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- A product-compatible map after adding ballast dimensions. -/
structure Ballast (S T : Scene) (k : ℕ) where
  y : S.Y → WeightSpace k → T.Y
  isApt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : S.Apt E) : T.IsApt (fun v : WithLp 2 (E × WeightSpace k) => y (a.y v.fst) v.snd)

namespace Ballast

variable {S T : Scene} {k : ℕ} (b : Ballast S T k)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def apt (a : S.Apt E) : T.Apt (WithLp 2 (E × WeightSpace k)) := ⟨_, b.isApt a⟩

theorem apt_y (a : S.Apt E) (v) : (b.apt a).y v = b.y (a.y v.fst) v.snd := rfl

@[simp] theorem y_zero : b.y 0 0 = 0 := by
  let a : S.Apt ℝ := Classical.ofNonempty
  simpa [apt_y] using (b.apt a).y_zero

theorem y_smul {c : ℝ} (hc : 0 ≤ c) (x z) : b.y (c • x) (c • z) = c • b.y x z := by
  obtain ⟨a,v,rfl⟩ := exists_y x
  rw [← a.y_smul hc]
  exact (b.apt a).y_smul hc (WithLp.toLp 2 (v,z))

end OAI.NumberTheory.RankCircuits.Scene.Ballast
