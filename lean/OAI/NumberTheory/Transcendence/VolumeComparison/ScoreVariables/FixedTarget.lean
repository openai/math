module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables.Evaluation
public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.Upper
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Target

/-!
# The same prize

The wave sees both sector and coefficient via its monomial.
Thus it recovers our specific formula.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds Puiseux

open Filter Topology ExactCosts

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K F : Type} [Field K] [Field F]
  [Fintype Q] [Fintype C] [Nonempty C] [Fintype J] [NumberField K]
  {T : Test M Y Q C J K}
  {d : Level} {N : ℝ} {e : J → ℕ+} {S : J → ℝ} {s : GrowthBudget K e}
  (i : K →+* F) (hr : T.TestBound d N S s)

local notation "M'" => bands M Y C
local notation "Xₛ" => Q × M.port
local notation "G" => gust i hr

section
variable [Nonempty Q] (B : ConicProfile F)

theorem crest_ix (l : ℕ) (a ν) :
    vec ((G).crest l (ix l a ν)) =
      i ∘ T.sector l a ν ∘ shuffle (Fin l) M' Xₛ :=
  funext fun x => entry T i (shuffle _ _ _ x) a ν

theorem crest_nonzero (l : ℕ) (a ν) :
    vec ((G).crest l (ix l a ν)) ≠ 0 ↔ T.sector l a ν ≠ 0 := by
  rw [crest_ix,Function.ne_iff,Function.ne_iff]
  simp only [Function.comp_apply,Pi.zero_apply,map_ne_zero]
  exact ((shuffle (Fin l) M' Xₛ).surjective.exists (p := fun x => T.sector l a ν x ≠ 0)).symm

theorem same_prize (h : ℝ) {l : ℕ} (hl : 0 < l) (a ν)
    (hn : T.sector l a ν ≠ 0) :
    (G).value B h l (ix l a ν) = T.prize B i e d.lam S h l a ν := by
  rw [TensorSeries.value, fee_ix _ _ _ (T.sector_valid hn).2, crest_ix,
    ← Function.comp_assoc, TensorSeries.scene, amp_cold, Test.prize, breadth_pi,
    Fintype.card_fin, breadth]
  field_simp
  ring

theorem wool (h : ℝ) {l : ℕ} (hl : 0 < l) :
    (G).values B h l = T.prizes B i e d.lam S h l := by
  ext p
  constructor
  · rintro ⟨r,hn,rfl⟩
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    obtain ⟨a,ν,rfl⟩ := entry_tagged T i (shuffle _ _ _ x) r hx
    have v := (crest_nonzero i hr l a ν).mp hn
    exact ⟨a,ν,v,(same_prize i hr B h hl a ν v).symm⟩
  · rintro ⟨a,ν,hn,rfl⟩
    exact ⟨ix l a ν,(crest_nonzero i hr l a ν).mpr hn, same_prize i hr B h hl a ν hn⟩

theorem peak (h : ℝ) {l : ℕ} (hl : 0 < l) :
    (G).peak B h l = T.peak B i e d.lam S h l :=
  congrArg sSup (wool i hr B h hl)

theorem tide : (G).tide B = T.tide B i e d.lam S :=
  funext fun _ => limsup_congr ((eventually_gt_atTop 0).mono fun _ => peak i hr B _)

theorem target : (G).target B = T.target B i e d.lam S := by
  rw [TensorSeries.target, tide]; rfl

end

include hr in
theorem leeway [Nonempty Q] {l : ℕ} {a : J → ℤ} {ν : C → ℤ}
    (hn : T.sector l a ν ≠ 0) :
    0 ≤ a + l • s.m := by
  let f := RingHom.id K
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* Arith.completedAt none))
  have hs : 0 ≤ ix l a ν + l • (net s N).m :=
    ((gust f hr).power_high l none σ).pole _
      (fun z => (crest_nonzero f hr l a ν).mpr hn (congrArg vec z))
  intro j
  have h := hs (.inl j)
  rw [Pi.add_apply,Pi.smul_apply,old_m] at h
  change 0 ≤ pad old a (old j) + 0 + _ at h
  rw [pad_apply,add_zero] at h
  exact h

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {V : Set RPlace} (r : Roof F V)

include hr in
theorem floats : T.Floats r.bench i e d N S := by
  have cap0 := mul_nonneg (invoice_pos N).le d.R_pos.le
  have cap : 2*cash d N ≤ invoice N * d.R := by
    rw [cash,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by linarith [allowance_le_invoice N,one_le_allowance N]) d.R_pos.le
  cases isEmpty_or_nonempty Q with
  | inl he =>
    refine ⟨fun _ => isEmptyElim (Classical.ofNonempty (α := Q)), fun h _ =>
      (eventually_gt_atTop 0).mono (fun l hl => by
        rw [T.peak_empty _ _ _ _ _ _ hl, abs_zero]; exact cap0),
      ?_,?_⟩
    · rw [T.target_empty,funext (T.tide_empty _ _ _ _ _)]
      exact tendsto_const_nhds
    · rw [T.target_empty,abs_zero]
      exact cap0
  | inr =>
    constructor
    · intro _ h hh l hl
      rw [← wool i hr r.bench h hl, ← peak i hr r.bench h hl]
      exact (G).maximum _ hh hl
    · intro h hh
      filter_upwards [eventually_gt_atTop 0,(G).peak_low r hh] with l hl hp
      rw [← peak i hr r.bench h hl, abs_le]
      rw [neg_mul] at hp
      exact ⟨(neg_le_neg cap).trans hp, ((G).peak_le _ hh hl).trans cap⟩
    · rw [← tide i hr, ← target i hr]
      exact (G).tide_limit r
    · rw [← target i hr]
      exact ((G).target_abs r).trans cap

end OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables
