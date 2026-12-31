module

public import OAI.NumberTheory.Langlands.AR.Passive
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AR.Hom.HomBasic

/-!
# Idle passive step

Degenerate law with zero rate. This gives an admissible identity step, so we can
use the rank realization intended to carry passive structure even though here
we want unstabilized prices.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
open AR Panel MeasureTheory
open scoped Ac

private def law : Law Unit where
  rate := 0
  rate_nonneg := le_rfl
  pair _ _ _ := Measure.dirac 0
  prob _ _ _ := by infer_instance
  mom _ _ _ := by simp

private def gate : Gen Unit → Bool
  | .gate _ => true
  | @Gen.proj _ _ _ _ _ t => decide (t ≤ 0)

section
variable {A B : Ac.{0}} (F : AF A B)

private def act : Action Unit F := fun g => if gate g then .id _ else 0

private theorem algebra : (act F).Algebraic := by
  intro _ _ h X
  cases h <;> simp [Word.proj, Word.gate, Action.eval, act, gate]
  all_goals split_ifs <;> simp
  rename_i he hn
  exfalso
  exact hn (le_trans (by assumption) he)

private theorem priced {w p} (h : law.Prices w p) (X) :
    p = 0 ∧ ((act F).eval w).app X = 0 ∨ p = 1 ∧ ((act F).eval w).app X = aid _ := by
  induction h with
  | single _ _ t =>
    by_cases ht : t ≤ 0 <;> simp [law, Page.gauss, Word.proj, act, gate, ht,
      Measure.real, Set.indicator]
  | pair _ _ _ s t =>
    by_cases hs : s ≤ 0 <;> by_cases ht : t ≤ 0 <;>
      simp [law, Word.proj, act, gate, hs, ht, Measure.real,
        Set.indicator, Prod.le_def]
  | compl _ ih =>
    rcases ih with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h]

private theorem prices (A : Ac) [Abel A] [Measured A] : (act (.id A)).Prices law := by
  intro w p h X
  rcases priced (.id A) h X with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> simp [e]

end

variable {I : Type} {n : I → ℝ} (R : AR n)

private def cell (F : Hom R R) (g : Gen Unit) : F.Cell F where
  row := act F.row g
  gen := act F.gen g
  loc v := act (F.loc v) g
  gen_sq X := by
    by_cases h : gate g <;> simp [act, h]
  loc_sq v X a b := by
    by_cases h : gate g <;> simp [act, h]

@[implicit_reducible]
private def step : Passive Unit R R := ⟨.id R, cell R _⟩

private theorem valid : (step R).Valid law where
  toScales := Hom.scales_id _
  row_alg := algebra _
  gen_alg := algebra _
  loc_alg _ := algebra _
  gen_prices := prices _
  loc_prices _ := prices _
  rect_le {w p} hp {X} U := by
    change _ ≤ R.d X ((R.gen.map (((act (.id R.C)).eval w).app X)).push ((Hom.id R).genSub U))
    rw [Hom.genSub_id]
    rcases priced (.id R.C) hp X with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h]

private theorem swap : (step R).HasSwap (step R) := by
  have inv {A : Ac} (X : A) : (aid X).IsIso := (IsoA.refl X).hom_isIso
  refine ⟨cell R _ (.gate 1), ⟨fun _ => inv _, fun _ => inv _, fun _ _ => inv _⟩, ?_, ?_, ?_⟩
  · intro g X
    exact (Mor.seq_aid (((step R).rowOp g).app X)).trans (Mor.aid_seq _).symm
  · intro g X
    exact (Mor.seq_aid (((step R).genOp g).app X)).trans (Mor.aid_seq _).symm
  · intro v g X
    exact (Mor.seq_aid (((step R).locOp v g).app X)).trans (Mor.aid_seq _).symm

public theorem idle :
    ∃ (ops : Gen Unit → (Hom.id R).Cell (Hom.id R)) (L : Panel.Law Unit),
      let p : Passive Unit R R := ⟨Hom.id R, ops⟩
      p.Valid L ∧ p.HasSwap p :=
  ⟨cell R _, law, valid R, swap R⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
