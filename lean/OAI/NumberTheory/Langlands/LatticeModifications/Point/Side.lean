module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Chant
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Good.Spread
import Mathlib.Tactic.Linarith

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

variable {b : Buffet}

lemma Hot.shy {I : Type*} [LinearOrder I] [OrderTop I] (x : Hot I) :
    x.idx ≠ ⊤ := by
  rcases x with ⟨c,h⟩
  cases c <;> first | assumption | contradiction

lemma Tight.dose {I : Type*} [Top I] {T : I → ℝ} (t : Tight T b.Z)
    (g : b.Good) (x : Hot I) :
    b.dose T x ∈ Set.Icc (b.B/b.Z) b.W := by
  have le : b.B ≤ b.W := le_mul_of_one_le_left g.B.le g.width
  rcases x with ⟨c,h⟩
  cases c with
  | hi i e =>
    exact ⟨(div_le_self g.B.le (one_le_two.trans t.rich)).trans le,le_rfl⟩
  | lo i e =>
    have k : 1 ≤ T i - 1 := by linarith only [t.early i e]
    exact ⟨div_le_div_of_nonneg_left g.B.le (zero_lt_one.trans_le k)
      (by linarith only [(t.all i).2]),(div_le_self g.B.le k).trans le⟩
  | tip => contradiction

lemma Buffet.Good.stretch {J : Type*} (g : b.Good) (d : Option J) :
    b.stretch d ∈ Set.Icc 1 b.D := by
  cases d
  · exact ⟨one_le_two.trans g.time,le_rfl⟩
  · exact ⟨le_rfl,one_le_two.trans g.time⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Point
