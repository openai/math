module

public import OAI.NumberTheory.Langlands.LatticeModifications.ContactDepth
public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement.Profile

/-!
# Panel speeds to box speeds
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
variable {n : ℕ} {E Leg : Type}

namespace Profile
variable (P : Profile n E)

/-- Extend an output-panel weight to a vertex/auxiliary weight, with initial
speed p times the final (or 1 if there are no legs). -/
def boxWeight (p : ℝ) (w : P.Panel → ℝ) : P.BoxIdx → ℝ :=
  let g i := w (.inl i)
  let z := Fin.cases 1 (fun i => p * g i) (Fin.last _)
  Sum.elim (Fin.cases z g) (fun i => w (.inr i))

variable (p : ℝ) (w : P.Panel → ℝ)

@[simp]
lemma boxWeight_out (i : P.Panel) :
    P.boxWeight p w (P.outIdx i) = w i := by
  cases i <;> rfl

@[simp]
lemma boxWeight_succ (i : P.Leg) :
    P.boxWeight p w (.inl i.succ) = w (.inl i) :=
  rfl

lemma boxWeight_zero :
    P.boxWeight p w (.inl 0) =
    Fin.cases 1 (fun i => p * w (.inl i)) (Fin.last _) :=
  rfl

lemma boxWeight_frame :
    (Fin.last P.word.length = 0 ∧ P.boxWeight p w (.inl 0) = 1)
    ∨ (∃ i : P.Leg, Fin.last _ = i.succ ∧
      P.boxWeight p w (.inl 0) = p * w (.inl i)) := by
  rw [boxWeight_zero]
  generalize Fin.last _ = x
  cases x using Fin.cases with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ i => exact Or.inr ⟨i, rfl, rfl⟩

lemma boxWeight_fast (hp : 1 ≤ p) (pos : ∀ i, 0 < w i)
    (anti : StrictAnti fun i => w (.inl i))
    (spread : ∀ i j, w (.inl j) < p * w (.inl i)) :
    Fast p (P.boxWeight p w) := by
  have fst (i : P.Leg) :
      P.boxWeight p w (.inl i.succ) < P.boxWeight p w (.inl i.castSucc) := by
    generalize h : i.castSucc = j
    rw [boxWeight_succ]
    cases j using Fin.cases with
    | zero =>
      rcases P.boxWeight_frame p w with ⟨hz, _⟩ | ⟨k, _, hk⟩
      · have := congrArg Fin.val hz
        exact (Nat.ne_of_gt (Fin.pos i) this).elim
      · rw [hk]
        exact spread ..
    | succ k =>
      rw [boxWeight_succ]
      apply anti
      have : i.val = k.val + 1 := congrArg Fin.val h
      change k.val < i.val
      exact this ▸ Nat.lt_succ_self _
  refine ⟨⟨?_, fun i => (fst i).le, ?_⟩, fst⟩
  · rintro (i | i)
    · cases i using Fin.cases with
      | zero =>
        rcases P.boxWeight_frame p w with ⟨_, hz⟩ | ⟨k, _, hk⟩
        · rw [hz]
          exact zero_lt_one
        · rw [hk]
          exact mul_pos (zero_lt_one.trans_le hp) (pos _)
      | succ i => exact pos (.inl i)
    · exact pos (.inr i)
  · rcases P.boxWeight_frame p w with ⟨hz, h⟩ | ⟨k, he, hk⟩
    · rw [hz, h, mul_one]
      exact hp
    · rw [hk, he, boxWeight_succ]

end Profile

namespace Arrangement
variable (A : Arrangement n E Leg)

/-- Folded native box speeds for panel speeds `w`. -/
def boxSpeed (p : ℝ) (w : A.clock.Panel → ℝ) : A.profile.BoxIdx → ℝ :=
  A.profile.boxWeight p (w ∘ A.panelEquiv)

lemma boxSpeed_fast {p : ℕ} {w} (hp : 0 < p) (h : A.clock.Native p A.order w) :
    Profile.Fast p (A.boxSpeed p w) := by
  apply Profile.boxWeight_fast _ _ _ (by exact_mod_cast Nat.succ_le_of_lt hp)
    (fun i => h.pos _)
  · intro i j lt
    exact ((A.order_pairwise _).mp h.pairwise i j lt)
  · intro i j
    exact h.ratio (A.legEquiv i) (A.legEquiv j)

@[simp]
lemma boxSpeed_out (p w) (i : A.profile.Panel) :
    A.boxSpeed p w (A.profile.outIdx i) = w (A.panelEquiv i) :=
  Profile.boxWeight_out ..

end Arrangement
end OAI.NumberTheory.Langlands.LatticeModifications
