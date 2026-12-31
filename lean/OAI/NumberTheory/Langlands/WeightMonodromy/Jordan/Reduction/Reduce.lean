module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Reduction
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Scan
import OAI.NumberTheory.Langlands.Equip.HidePre

/-!
# Transport between alphabets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

namespace Reduction

variable {P Q : Pad} (f : Reduction Q P) {I : Tags}

theorem copies_pull (A : Pack P I) (n) (i) :
    copies (f.pull A) n i = (copies A n i).comap (f.word n) := by
  ext w
  change (∀ k, f.map n (w k) ∈ A n i) ↔ ∀ k, f.map n (w (f.atIndex n k)) ∈ A n i
  exact (f.atIndex n).surjective.forall

include f in
theorem count (n) : Q.count n = P.count n :=
  congrArg _ (Nat.card_congr (f.atIndex n).symm)

variable {A : Pack P I}

theorem hides {r : Read P.paper I} (h : Hides r A) : Hides (f.pre r) (f.pull A) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun n i => ?_⟩
  change ((f.equip n).pre (r n i)).hideCost (copies _ _ _) ≤ _
  rw [copies_pull, Equip.hideCost_pre]
  change _ ≤ c * (Q.count n * Q.unit.cost n)
  rw [f.count, f.unit]
  exact h n i

theorem good (ha : Good A) : Good (f.pull A) := (f.hides ha.hides).good

theorem pull_mono : Monotone (f.pull (I := I)) :=
  fun _ _ h n i _ hw => h n i hw

theorem pull_blanket (R : Kernel P) :
    f.pull (I := I) (blanket R) = blanket (f.pullK R) := rfl

variable {T : Tube.{0}}

namespace Sync

variable {f} {B : Sheet T Q.paper I} {S : Sheet T P.paper I}

/-- Named accessor. -/
theorem lit_eq (h : f.Sync B S) (r : Read P.paper I) :
    Near (B.ev (lit (f.pre r))) (S.ev (lit r)) := h r

theorem pos (h : f.Sync B S) (ha : Good A) :
    Near (B.pos (f.pull A)) (S.pos A) :=
  ((f.hides ha.hides).pos B).trans (h _)

theorem flag (h : f.Sync B S) (R : Kernel P) :
    Near (B.flag (f.pullK R)) (S.flag R) :=
  h.pos (A := blanket R) (good_pack _)

theorem due (h : f.Sync B S) (F : Fee P) :
    Near ((f.fee F).due B) (F.due S) :=
  (h.flag _).add ((h.flag _).smul F.bonus)

theorem test (h : f.Sync B S) (F : Fee P) (ha : Good A) (j : ℕ) :
    Near ((f.fee F).test B (f.pull A) j) (F.test S A j) :=
  (h.pos ha).add (((h.flag _).smul _).add ((h.flag _).smul (j * F.bonus)))

end Sync
end Reduction

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
