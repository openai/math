module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Arena
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Lax.Slack
public import OAI.NumberTheory.Langlands.LatticeModifications.License

/-!
# Universal book of frame tolerances
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer


def Syllabus (r : Reservoir) (D : ℕ) : Set Tolerance :=
  {t | ∀ d k, 0 < d → 0 < k → d * k = D → ∃ s ∈ r.available d k, Lax s t}

def book (r : Reservoir) : Tuning where
  list := Syllabus r
  tunes D ε he := by
    obtain ⟨t, le, ht⟩ := Lax.finite
      (fun i : Fin D × Fin D => r.available (i.1.val+1) (i.2.val+1))
      (fun _ => r.adequate _ _ (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) ε he
    refine ⟨t, ?_, le⟩
    rintro (_|d) (_|k) hd hk e
    · omega
    · omega
    · omega
    have leD : d+1 ≤ D := by rw [← e]; exact Nat.le_mul_of_pos_right _ hk
    have leK : k+1 ≤ D := by rw [← e]; exact Nat.le_mul_of_pos_left _ hd
    exact ht (⟨d, leD⟩, ⟨k, leK⟩)

universe u

lemma Proficient.slack {r} (p : Proficient.{u} r) {D t} (h : t ∈ (book r).list D)
    (d k : ℕ) (hd : 0 < d) (hk : 0 < k) (e : d * k = D) :
    ∃ s, Lax s t ∧ Tame.{u} d k s := by
  obtain ⟨s, hs, lt⟩ := h d k hd hk e
  exact ⟨s, lt, p.tame hd hk s hs⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
