module

public import OAI.NumberTheory.Langlands.EN.SwapDefs
public import OAI.NumberTheory.Langlands.LabelFamily.Oversized
import OAI.NumberTheory.Langlands.Lab.Gate.UltraGate
import OAI.NumberTheory.Langlands.LabelFamily.UltraGerm

/-! # Arbitrarily many spectator copies in the oversized kit -/

public section

namespace OAI.NumberTheory.Langlands.LabelFamily

open Lab Filter

variable {I : Type}

private def copies {K : LabelKit} (A : Lab K) : ℕ → Lab K
  | 0 => K.unit
  | n+1 => A.prod (copies A n)

private theorem of_eventual_eq {F : LabelFamily I} {A B : Lab F.kit}
    (h : ∀ᶠ i in F.U.f, A.seq i = B.seq i) :
    Nonempty (Gate A B) := by
  classical
  have aux (K : LabelKit) (x y : Lab K) :
      ∃ f : Map x y, x = y → Function.Bijective f := by
    by_cases e : x = y
    · subst y; exact ⟨.id _, fun _ => Function.bijective_id⟩
    · exact ⟨.const _ _ Classical.ofNonempty, fun h => (e h).elim⟩
  choose f hf using fun i => aux _ (A.seq i) (B.seq i)
  exact ⟨.ultraMap _ _ f (h.mono hf)⟩

theorem absorb_oversized (F : LabelFamily I) [F.U.CI] :
    EN.Absorb F.oversized.kit := by
  intro A
  obtain ⟨g, hg⟩ := UFrame.CI.exists_tendsto F.U
  refine ⟨fun n => F.oversized.germ (fun i => copies (A.seq i) (g i - n)) trivial,
    fun n => of_eventual_eq ?_⟩
  filter_upwards [tendsto_atTop.mp hg (n+1)] with i hi
  change copies (A.seq i) (g i - n) = (A.seq i).prod (copies _ (g i - (n + 1)))
  rw [show g i - n = g i - (n+1) + 1 by omega, copies]

end OAI.NumberTheory.Langlands.LabelFamily
