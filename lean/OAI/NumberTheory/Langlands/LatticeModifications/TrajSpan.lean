module

public import OAI.NumberTheory.Langlands.LatticeModifications.TrajHorizon
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette

/-! # Variant slabs have full span and balanced mass -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Real

namespace ClockData

variable {Leg : Type} [Fintype Leg] (c : ClockData Leg)

lemma exp_variant (t : c.Color) (j : c.Jump) :
    ∑ v, exp (c.variantColor t v j) =
      Fintype.card c.Variant * exp (t j) := by
  suffices ∑ v, exp (c.variantColor t v j) =
      ∑ _ : c.Variant, exp (t j) by simpa
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type]
  refine congrArg₂ (·+·) rfl (congrArg₂ (·+·) ?_ rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [Fintype.sum_bool, Fintype.sum_bool]
  rw [add_comm, ← two_mul]
  exact c.len_wiggle_sum t k j

omit [Fintype Leg] in
lemma variant_ne {t : c.Color} {j} (hj : 0 < c.slack t j) :
    c.variantColor t (some (.inl (j,true))) j ≠ c.variantColor t none j := by
  change c.wiggle t j true j ≠ t j
  rw [wiggle_self]
  exact (lt_add_of_pos_right _ (log_pos (by simpa [wiggleScale]))).ne'

end ClockData

namespace FieldSetup.QuakeShape

open Digit

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} (a : S.QuakeShape) (p : Nat.Primes) (s : Bool)
  (b : Option S.clock.Aux)

lemma panel_injective : Function.Injective (a.panel s b) := by
  cases b with
  | none =>
    exact fun _ _ h ↦ (a.arr s).legEquiv.injective (Sum.inl.inj h)
  | some _ =>
    intro (i : Fin 1) (j : Fin 1) _
    exact Subsingleton.elim ..

lemma jumpLo_injective : Function.Injective (a.jumpLo s b) :=
  fun _ _ h ↦ a.panel_injective s b (congrArg Sigma.fst h)

lemma jumpHi_injective : Function.Injective (a.jumpHi s b) :=
  fun _ _ h ↦ a.panel_injective s b (congrArg Sigma.fst h)

lemma lo_ne_hi (i j) : a.jumpLo s b i ≠ a.jumpHi s b j := by
  intro h
  have e := congrArg (fun j : S.clock.Jump => j.2.val) h
  cases b with
  | none => exact (by decide : 1 ≠ (3 : ℕ)) e
  | some _ => exact (by decide : 0 ≠ (1 : ℕ)) e

lemma lo_pos {t} (h : S.clock.Basic t) (i) :
    0 < S.clock.slack t (a.jumpLo s b i) := by
  cases b with
  | none =>
    exact h.slack_pos (by exact Nat.zero_lt_succ 0) (by exact (by decide : 2 < 5))
  | some j => exact h.aux_slack_pos j _

lemma hi_pos {t} (h : S.clock.Basic t) (i) :
    0 < S.clock.slack t (a.jumpHi s b i) := by
  cases b with
  | none =>
    exact h.slack_pos (by exact Nat.zero_lt_succ 2) (by exact (by decide : 4 < 5))
  | some j => exact h.aux_slack_pos j _

lemma variant_wiggles {t} (h : S.clock.Basic t) :
    Round.Wiggles (fun v => a.round p s (S.clock.variantColor t v) b) none := by
  constructor
  · intro i
    use some (.inl (a.jumpLo s b i,true))
    simp only [round, Round.ofPairs_left, Round.ofPairs_mid]
    exact ⟨S.clock.variant_ne (a.lo_pos s b h i),
      fun j hj => S.clock.wiggle_of_ne t _ true ((a.jumpLo_injective ..).ne hj),
      funext fun j => S.clock.wiggle_of_ne t _ true (a.lo_ne_hi s b i j).symm⟩
  · intro i
    use some (.inl (a.jumpHi s b i,true))
    simp only [round, Round.ofPairs_left, Round.ofPairs_mid]
    exact ⟨S.clock.variant_ne (a.hi_pos s b h i),
      fun j hj => S.clock.wiggle_of_ne t _ true ((a.jumpHi_injective ..).ne hj),
      fun j => S.clock.wiggle_of_ne t _ true (a.lo_ne_hi s b j i)⟩

variable {b}

private lemma on_cuts (w : a.Horizon s b)
    (P : (S.clock.Color → ℝ) → Prop)
    (jump : ∀ j, P (fun t => t j)) (zero : P (fun _ => 0))
    (add : ∀ f, P f → P (fun t => f t + logP p)) :
    P (fun t => (a.slab p s t w).start) ∧ P (fun t => (a.slab p s t w).stop) := by
  have left i : P (fun t => (a.round p s t b).left i) := by
    induction i using Fin.lastCases with
    | cast i => simpa only [round,Round.ofPairs_left] using jump (a.jumpLo s b i)
    | last =>
      simp only [round, Round.ofPairs, Fin.lastCases_last]
      split
      · exact add _ (jump _)
      · exact zero
  rcases w with ⟨i,_|_⟩|_
  · exact ⟨jump (a.jumpHi s b i),left _⟩
  · exact ⟨left _,jump (a.jumpHi s b i)⟩
  · exact ⟨left _,add _ (left _)⟩

lemma continuous_cuts (w : a.Horizon s b) :
    Continuous (fun t => (a.slab p s t w).start) ∧
    Continuous (fun t => (a.slab p s t w).stop) :=
  a.on_cuts p s w _ continuous_apply continuous_const (fun _ h => h.add continuous_const)

lemma variant_mass (w : a.Horizon s b) (t) :
    ∑ v, (a.slab p s (S.clock.variantColor t v) w).mass =
      Fintype.card S.clock.Variant * (a.slab p s t w).mass := by
  let P (f : S.clock.Color → ℝ) := ∑ v, exp (f (S.clock.variantColor t v)) =
    Fintype.card S.clock.Variant * exp (f t)
  have add : ∀ f, P f → P (fun t => f t + logP p) := by
    intro f hf
    unfold P at *
    simp only [exp_add, ← Finset.sum_mul, hf, ← mul_assoc]
  obtain ⟨h,g⟩ := a.on_cuts p s w P (S.clock.exp_variant t)
    (by simp only [P, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]) add
  simp only [P] at h g
  simp only [Slab.mass, Finset.sum_sub_distrib, h, g, mul_sub]

end FieldSetup.QuakeShape
end OAI.NumberTheory.Langlands.LatticeModifications
