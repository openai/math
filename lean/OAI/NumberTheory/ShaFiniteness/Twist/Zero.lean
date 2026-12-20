module

public import OAI.NumberTheory.ShaFiniteness.Twist.GridBounds

/-!
# Splitting field for the cocycle and division points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Twist
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real Module

variable {E : Geo} (T : Twist E) (m : ℕ)

/-- Field of definition of the twisted zero and the m-grid. -/
def splitting : Amb := T.field (gridField E m) 0

instance [NeZero m] : NumberField (T.splitting m) :=
  T.numberField_field _ (Algebraic E).zero_mem

lemma defined_splitting : T.Defined (T.splitting m) 0 :=
  T.defined_field _ (Algebraic E).zero_mem

lemma grid_splitting : grid m ≤ OAI.NumberTheory.ShaFiniteness.Defined E (T.splitting m) :=
  gridField_le.mp (T.le_field _ _)

lemma fixes_splitting {g : AutC} :
    Fixes g (T.splitting m) ↔ Fixes g (gridField E m) ∧ T.coc g = 0 := by
  rw [splitting, T.fixes_field_iff (Algebraic E).zero_mem, twist_zero]

namespace Killed

variable {T m} [NeZero m]

lemma galois_splitting (k : T.Killed m) : IsGalois ℚ (T.splitting m) := by
  apply isGalois_of_conj
  intro g f h
  rw [fixes_splitting] at h ⊢
  constructor
  · intro x hx
    change g.symm (f (g x)) = x
    rw [h.1 _ (map_mem_galois _ g hx), g.symm_apply_apply]
  · rw [mul_assoc, coc_mul, coc_mul, h.2, zero_add,
      fixes_gridField.mp h.1 _ (mem_grid.mpr (k g)),
      ← coc_mul, inv_mul_cancel, coc_one]

lemma finrank_splitting (k : T.Killed m) : finrank ℚ (T.splitting m) ≤ m^6 := by
  rw [splitting, T.finrank_field _ (Algebraic E).zero_mem,
    show m^6 = m^2 * m^4 by ring]
  refine Nat.mul_le_mul ?_ (finrank_gridField_le E m)
  have hf : (grid m : Set Pt).Finite := inferInstanceAs (Finite (Grid m))
  apply le_trans (Set.ncard_le_ncard _ hf)
  · rw [← Nat.card_coe_set_eq]
    exact (Nat.card_eq_fintype_card (α:=Grid m) |>.trans Grid.card).le
  rintro _ ⟨⟨g,_⟩,rfl⟩
  change T.twist g 0 ∈ grid m
  rw [twist_zero]
  exact k g

lemma log_finrank_splitting (k : T.Killed m) :
    log (finrank ℚ (T.splitting m)) ≤ 6 * log m := by
  have h := log_le_log (Nat.cast_pos.mpr finrank_pos) (Nat.cast_le.mpr k.finrank_splitting)
  rwa [Nat.cast_pow, log_pow, Nat.cast_ofNat] at h

lemma unram_splitting [Pads] (k : T.Killed m) {p : Nat.Primes} (good : E.Good p)
    (prime : ¬ p.val ∣ m) : Unram (T.splitting m) p :=
  Pads.unram_iff_inertia.mpr fun e g hg =>
    (T.fixes_splitting m).mpr
      ⟨Pads.unram_iff_inertia.mp (unram_gridField good prime) e g hg,
       k.coc_inertia good prime hg⟩

lemma rdLog_splitting [Pads] (k : T.Killed m) (S : Finset Nat.Primes)
    (good : ∀ p ∉ S, E.Good p) :
    rdLog (T.splitting m) ≤ (∑ p ∈ S, log p.val) + 7 * log m := by
  have := k.galois_splitting
  apply (rdLog_bound _ S m (fun p hp => k.unram_splitting (good p hp))).trans
  linarith only [k.log_finrank_splitting]

end Killed
end OAI.NumberTheory.ShaFiniteness.Twist
