module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.SpreadSequence

/-!
# Spread to all sufficiently refined desks via Filers

Adapts `Desk.schedule`, requiring positive indices in a given cofinal set.
-/

public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadSequence
open Filter

variable {K : IntermediateField ℚ ℂ} [Calendar] {P : Desk K → Prop}

lemma every (d : Desk K)
    (hit : ∀ F : SpreadSequence K, F.D 0 = d → ∃ i > 0, P (F.D i)) :
    ∀ᶠ E in atTop, P E := by
  have : Nonempty (Desk K) := ⟨d⟩
  by_contra bad
  rw [eventually_atTop] at bad
  push Not at bad
  let := Calendar.countable d
  obtain ⟨x,hx⟩ := exists_surjective_nat K
  have step (i : ℕ) (E : Desk K) : ∃ A ≥ E, (∃ a, A.val a = x i) ∧ ¬ P A := by
    obtain ⟨B,h,a,ha⟩ := Calendar.value E (x i)
    obtain ⟨A,g,hA⟩ := bad B
    exact ⟨A,h.trans g,⟨_, (Desk.arrow_val g a).trans ha⟩,hA⟩
  choose f le value miss using step
  let F : SpreadSequence K := {
    D := Nat.rec d f
    mono := monotone_nat_of_le_succ (fun i => le i _)
    cover a := by
      obtain ⟨i,rfl⟩ := hx a
      exact ⟨i+1,value i _⟩ }
  obtain ⟨_ | i, pos, good⟩ := hit F rfl
  · exact lt_irrefl _ pos
  exact miss i _ good

lemma after (d : Desk K)
    (h : ∀ F : SpreadSequence K, F.D 0 = d → ∀ᶠ i in atTop, P (F.D i)) :
    ∀ᶠ E in atTop, P E :=
  every d fun F e => ((eventually_gt_atTop 0).and (h F e)).exists

lemma eventually (h : ∀ F : SpreadSequence K, ∀ᶠ i in atTop, P (F.D i)) :
    ∀ᶠ E in atTop, P E := by
  cases isEmpty_or_nonempty (Desk K)
  · exact Eventually.of_forall isEmptyElim
  exact after Classical.ofNonempty fun F _ => h F

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadSequence
