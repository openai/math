module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Shuttle

/-!
# Rotation continuity in tags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

lemma turned_synch {z w : S.Timbre p} {d c : ℝ} (k : S.Leg → ℤ) (cd : c ≤ d)
    (cost : ∀ i, c ≤ (p : ℝ) ^ k i * d) (e : TagSynch d z w) :
    TagSynch c (turned k z) (turned k w) := by
  intro j
  cases j with
  | inl i =>
      rw [turned,turned,Tag.F_α,Tag.F_α,← map_sub]
      exact Tags.integralDepth_antitone (cost i)
        ((Tags.frob_zpow_mem_integralDepth _).mpr (e _))
  | inr j => exact e.mono cd (.inr j)

lemma turned_continuous (p : Nat.Primes) (k : S.Leg → ℤ) (c : ℝ) :
    ∃ d, ∀ {z w : S.Timbre p}, TagSynch d z w →
      TagSynch c (turned k z) (turned k w) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  obtain ⟨d,hd⟩ := (Set.finite_range (fun i => c / ((p : ℝ) ^ k i))).bddAbove
  refine ⟨max c d, fun e => turned_synch k (le_max_left ..) ?_ e⟩
  intro i
  exact (div_le_iff₀' (by positivity)).mp ((hd (Set.mem_range_self i)).trans (le_max_right ..))
