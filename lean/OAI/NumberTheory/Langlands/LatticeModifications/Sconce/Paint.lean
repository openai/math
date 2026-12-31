module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dab
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
import OAI.NumberTheory.Langlands.LatticeModifications.Frac

/-!
# Dabs

The pigment on each slot uses the wage widths, accounting for reservation.
A live reservation gives a strictly sourced pigment.
Removing workers on other chips doesn't change its wage per sigma.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

section
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*} {U : UFrame I} {r : Station I l y} {A : Badges} {j : ℕ} {P : Reserve}

private abbrev area (r : Station I l y) (P : Reserve) (b : Badge) :=
  (r.x b).width * WorkerSet.width (P b)

lemma slot_bold (h : r.Valid U A)
    (hP : ∃ b ∈ A.atSlot j, 0 < WorkerSet.width (P b)) :
    S.clock.Bold p (y j).order (r.s0.dab r.x P (A.atSlot j)) := by
  let J := A.atSlot j
  let w : J → ℝ := fun b => area r P b
  have wp : 0 < w := by
    refine lt_of_le_not_ge ?_ ?_
    · intro b
      exact mul_nonneg (by positivity) (WorkerSet.width_nn _)
    · obtain ⟨b,hb,e⟩ := hP
      exact fun h' => (mul_pos (Chip.width_pos _) e).not_ge (h' ⟨b,hb⟩)
  unfold Schedule.dab
  rw [← Finset.sum_attach]
  exact S.clock.bold_tint (fun b : J => r.s0.side b.val.col)
    (fun b => r.s0.color b.val.col) w wp fun b _ => by
      obtain ⟨hb,hj⟩ := Badges.mem_atSlot.mp b.property
      rw [← hj]
      exact h.strict _ hb

lemma slot_bold_or_zero (h : r.Valid U A) (P : Reserve) (j) :
    S.clock.Bold p (y j).order (r.s0.dab r.x P (A.atSlot j)) ∨
    r.s0.dab r.x P (A.atSlot j) = 0 := by
  by_cases g : ∃ b ∈ A.atSlot j, 0 < WorkerSet.width (P b)
  · exact .inl (slot_bold h g)
  · push Not at g
    right
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [le_antisymm (g b hb) (WorkerSet.width_nn _), mul_zero, zero_smul]

lemma live_bold (h : r.Valid U A) (hP : r.Live U P A) (hj : j ∈ A.slots) :
    S.clock.Bold p (y j).order (r.s0.dab r.x P (A.atSlot j)) := by
  obtain ⟨b,hb⟩ := h.flight.fastest hj
  obtain ⟨k,-,hk⟩ := hP _ hj _ hb 0
  exact slot_bold h ⟨b, hb.1, WorkerSet.width_pos.mpr ⟨k,hk⟩⟩

end

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

lemma mono_cost (s : Schedule c) (x : Badge → Chip) (P : Reserve)
    {A : Badges} {j : ℕ} (h : A.slots = {j}) :
    s.wage x P A = s.sigma A * c.lenRR 0 (c.bleed (s.dab x P A)) := by
  have hj : A.atSlot j = A := by
    ext b
    rw [Badges.mem_atSlot]
    exact and_iff_left_of_imp fun hb =>
      Finset.mem_singleton.mp (h ▸ Finset.mem_image_of_mem Badge.slot hb)
  simp [Schedule.wage,h,hj]

omit [Fintype Leg] in
lemma mono_dab {s : Schedule c} {x : Badge → Chip} {P : Reserve}
    {A : Badges} {b : Badge} (hb : b ∈ A)
    (hP : ∀ b' ∈ A, b' ≠ b → P b' = ⊥) :
    s.dab x P A =
      ((x b).width * WorkerSet.width (P b)) • c.ink (s.side b.col) (s.color b.col) := by
  refine Finset.sum_eq_single_of_mem _ hb fun b' hb' hn => ?_
  rw [hP b' hb' hn, WorkerSet.width_bot, mul_zero, zero_smul]

lemma mono_ratio {s : Schedule c} {x : Badge → Chip} {P : Reserve}
    {A : Badges} {b : Badge} (hb : b ∈ A) (h : A.slots = {b.slot})
    (hP : ∀ b' ∈ A, b' ≠ b → P b' = ⊥) :
    s.wage x P A / s.sigma A = s.wage x P {b} / s.sigma {b} := by
  rw [mono_cost _ _ _ h, mono_cost _ _ _ (show ({b} : Badges).slots = {b.slot} from
    Finset.image_singleton ..),
    mul_div_cancel_left₀ _ (s.sigma_pos _).ne',
    mul_div_cancel_left₀ _ (s.sigma_pos _).ne',
    mono_dab hb hP, Schedule.dab, Finset.sum_singleton]

end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
