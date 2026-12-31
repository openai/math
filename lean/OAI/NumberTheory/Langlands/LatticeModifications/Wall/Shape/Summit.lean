module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Scale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimArena

/-!
# Integration on the trim space via the arena homotopy
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]

open Classical in
def trimIntegral (m : ℕ) : CH (S.trim m) →ₗ[ℚ] ℚ :=
  if _ : Good S.arena then
    if h : Function.Bijective (S.leaveOrient m).eval then
      chDeg _ ∘ₗ (LinearEquiv.ofBijective _ h).symm.toLinearMap
    else 0
  else 0

variable [ArenaLaws R]

lemma trimIntegral_leave [Good S.arena] (m : ℕ) (z : CH S.arena) :
    S.trimIntegral m ((S.leaveOrient m).eval z) = chDeg _ z := by
  rw [trimIntegral,dite_eq_left (inferInstance : Good S.arena),
    dite_eq_left (ArenaLaws.leave S m).bijective.eval]
  simp

lemma arena_strong : S.arenaOrient.Strong (-S.dim : ℤ) :=
  (ArenaLaws.strong S).base _

lemma sound_leave (m : ℕ) :
    Sound S.arenaOrient (S.trimOrient m) (S.leaveOrient m) :=
  ⟨S.arena_strong.rep,(ArenaLaws.leave ..).rep,S.arenaOrient_comp _⟩

variable [TrimOrientLaws R] {m n : ℕ}

lemma lower_leave (h : (m : ℕ∞) ≤ n) :
    (S.leaveOrient m).thenAs (S.lowerTrimOrient h) (S.lowerTrim_leave h) =
      S.leaveOrient n :=
  ((S.sound_leave m).trans (S.sound_lowerTrim h) _).unique S.arena_strong (S.sound_leave _)

lemma trimIntegral_lower [Good (pt R.k)] [Good (S.trim m)] (h : (m : ℕ∞) ≤ n)
    (z : CH (S.trim m)) :
    S.trimIntegral n ((S.lowerTrimOrient h).eval z) = S.trimIntegral m z := by
  have := S.good_arena
  obtain ⟨z,rfl⟩ := (ArenaLaws.leave S m).bijective.eval.surjective z
  rw [← Op.thenAs_eval _ _ (S.lowerTrim_leave h) (S.sound_lowerTrim h).rep,
    lower_leave,trimIntegral_leave,trimIntegral_leave]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
