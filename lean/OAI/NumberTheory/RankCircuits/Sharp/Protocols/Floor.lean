module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Flying
public import OAI.NumberTheory.RankCircuits.Analytic.Calibration

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

open Analytic Filter

theorem debit (K : Type) [Field K] [NumberField K] {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ w in atTop, 4 * HR.rad K / exp w ≤ ε := by
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (4*HR.rad K/ε))]
    with w h using (by lcash only [p,show 4*HR.rad K/ε ≤ exp w from h])

theorem broad (K : Type) [Field K] [NumberField K] :
    ∀ᶠ w in atTop, 4 * HR.rad K ≤ exp w :=
  tendsto_exp_atTop.eventually (eventually_ge_atTop _)

theorem eventually_small (T : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ w in atTop, T * exp (-w) ≤ ε := by
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (T/ε))]
    with w h using (by lcash only [p,show T/ε ≤ exp w from h])

namespace Wing
variable (P)

theorem floor [IsGalois ℚ K] [Destruction P]
    (ι : K →+* F) (m : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ w in atTop, ∀ t : Wing, t.m = m → ∀ x : Batch P K,
      t.Fly ι w x → -ε ≤ t.deficit w x := by
  obtain ⟨T,_,c⟩ := Destruction.caps (P := P) ι m
  filter_upwards [eventually_small T p] with w h t rfl x f
  have e := c.cube x _ t.high_ratio f.tagged w f.cube
  rw [high_ell] at e
  unfold deficit fuel Wing.e
  have d : 0 < dimℚ K := by lcash only
  field_simp
  lcash only [p,h,e]

variable [Laws P]

theorem bounds [IsGalois ℚ K] [Destruction P] [Harvest P] (ι : K →+* F) (m : ℕ) :
    ∀ᶠ w in atTop, ∀ t : Wing, t.m = m → ∀ l ∈ t.lot P ι w,
      0 ≤ l.x ∧ -1 ≤ l.d := by
  filter_upwards [Wing.floor P ι m (by norm_num : (0:ℝ) < 1)] with w h t eq l hl
  obtain ⟨x,f,rfl⟩ := hl
  exact ⟨f.nonneg,h t eq x f⟩

theorem zero (ι : K →+* F) (t : Wing) (w : ℝ) :
    ∃ h ∈ t.lot P ι w, h.x ≤ 0 ∧ h.d ≤ w / t.L := by
  obtain ⟨d,e,h⟩ := Grading.fresh (P := P) Unit
  let x : Batch.On P K Unit :=
    ⟨_,d,fun _ _ => 0,fun _ _ _ => Subsingleton.elim ..⟩
  have c : Cubic w x.signal := by
    intro a i σ
    change |har σ 0| ≤ _
    simp; positivity
  refine ⟨_,⟨x.batch,⟨fun _ => PowerTag.const _ 0, c⟩,rfl⟩,?_⟩
  change t.cost _ ≤ 0 ∧ t.deficit w _ ≤ _
  change x.desk.e = _ at e
  change x.desk.ht = _ at h
  rw [cost,deficit,←t.energy,←t.height,e,h]
  simpa using (t.fuel_bounds (K := K) w).2

end Wing

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
