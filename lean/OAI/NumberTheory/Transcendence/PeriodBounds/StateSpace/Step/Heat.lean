module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.BandReadings
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Hull
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropCross
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseDistance

/-!
# Heating the pad — finite-band readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Heat

variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Finite ι]

open CuspComparison

lemma step_dark (R : ℕ) :
    ((Region.dark R).all ι).step A t 0 = A.anchor _ t.l := by
  apply DigitBand.steps_cold
  intro i
  simp [Region.len]

lemma reading_eq {X Y : Type} [Alphabet X] (f : X → Y) :
    reading A t f = reread A t.l t.u f := rfl

lemma heats_reading {R : ℕ} {Y : Type} (f : innerLabels ι R → Y) :
    Heats t (reading A t f) := by
  exact subset_diskHull _ ⟨_, f, rfl⟩

lemma heats_step (R : ℕ) :
    Heats t (((Region.dark R).all ι).step A t 0) := by
  rw [step_dark, ← reread_const t.le ()]
  exact heats_reading (fun _ => ())

lemma heats_body (R : ℕ) : StateHull {v : A (innerLabels ι R) | Heats t v} := by
  exact body_diskHull ⟨_, _, fun _ => (), rfl⟩

lemma rawOn_reading {R : ℕ} {B : DigitBand ι} (h : (Region.dark R).all ι ≤ B)
      {Y : Type} (f : innerLabels ι R → Y) :
    rawOn t (reading A t f) B = reading A t (DigitBand.focusHead h f) := by
  rw [rawOn, dite_eq_left h, DigitBand.grow, DigitBand.Parts.splice, DigitBand.Parts.splice,
    reading_eq, reading_eq, ← reread_const t.le (), ← reread_id t.le,
    reread_pack t.le, run_reread t.le, reread_pack t.le, run_reread t.le]
  exact reread_congr t.le (fun _ _ h => congrArg Prod.snd h) (fun _ _ h => Prod.ext rfl h)

variable [A.FlagInterpolation] [A.Fold]

section
variable [DigitBand.CropFacts]

lemma rawOn_heats {R : ℕ} {B : DigitBand ι} (h : (Region.dark R).all ι ≤ B) :
    (fun v => rawOn t v B) '' {v : A (innerLabels ι R) | Heats t v} =
    diskHull {x | ∃ (Y : Type) (f : innerLabels ι R → Y), x = reading A t (DigitBand.focusHead h f)} := by
  have hi : Isometry (fun v : A (innerLabels ι R) => rawOn t v B) := by
    simpa only [rawOn, dite_eq_left h] using DigitBand.isometry_grow t h
  have hw : WMap (fun v : A (innerLabels ι R) => rawOn t v B) := by
    simpa only [rawOn, dite_eq_left h] using DigitBand.wMap_grow t h
  rw [show {v : A (innerLabels ι R) | Heats t v} = diskHull _ from rfl,
    image_diskHull _ hi hw]
  swap; · exact ⟨_, _, fun _ => (), rfl⟩
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨_,f,rfl⟩, rfl⟩
    exact ⟨_,f,rawOn_reading h f⟩
  · rintro ⟨_,f,rfl⟩
    exact ⟨_,⟨_,f,rfl⟩,rawOn_reading h f⟩

variable [Arena.Facts]

lemma lower_rawOn {R : ℕ} {v : A (innerLabels ι R)} (h : Heats t v) (B : DigitBand ι) :
    Arena.Lower t.l (rawOn t v B) := by
  by_cases k : (Region.dark R).all ι ≤ B
  · have a := Set.mem_image_of_mem (fun v => rawOn t v B)
      (show v ∈ {v | Heats t v} from h)
    rw [rawOn_heats k] at a
    refine a _ (Arena.isClosed_lower _) (fun _ x _ y => Arena.Lower.chord x y)
      Arena.lower_wCenter ?_
    rintro _ ⟨_,f,rfl⟩
    exact lower_reread t.le _
  rw [rawOn, dite_eq_right k, DigitBand.step, DigitBand.steps, DigitBand.Parts.splice]
  exact Arena.Lower.run (Arena.Lower.pack (Arena.lower_anchor A _)
    (Arena.Lower.mono (Arena.lower_anchor A _) t.le)) _

variable [Arena.ReynoldsFact]

lemma caps_warmOn {R : ℕ} {v : A (innerLabels ι R)} (h : Heats t v) (B : DigitBand ι) :
    Arena.Caps t.l t.u (warmOn t v B) := by
  exact ⟨t.le, Arena.lower_reynolds (lower_rawOn h B) t.le, Arena.upper_reynolds _ _⟩

end

variable [AmbientSpace.AmbientFacts]

lemma embed_rawOn {R : ℕ} (v : A (innerLabels ι R)) {B : DigitBand ι}
      (h : (Region.dark R).all ι ≤ B) :
    AmbientSpace.embed t (rawOn t v B) = AmbientSpace.embed t v := by
  rw [rawOn, dite_eq_left h, AmbientSpace.embed_grow]

lemma heats_dist {R : ℕ} {v : A (innerLabels ι R)} (h : Heats t v) :
    dist (AmbientSpace.embed t v) (AmbientSpace.step A t ι 0) ^ 2 ≤
      t.width ^ 2 * Nat.card ι * R * Real.log Digit.val := by
  have lo : ((Region.dark R).all ι).lo ≤ (fun _ => 0) :=
    fun _ => neg_nonpos.mpr (Int.natCast_nonneg R)
  have e : AmbientSpace.step A t ι 0 = AmbientSpace.embed t (((Region.dark R).all ι).step A t 0) :=
    AmbientSpace.steps_embed _ lo le_rfl
  have d : width (innerLabels ι R) = Nat.card ι * R * Real.log Digit.val := by
    simp [innerLabels, width_all, Region.len]
  rw [e, AmbientSpace.dist_embed, step_dark, mul_assoc (t.width^2), mul_assoc (t.width^2), ← d]
  refine (Real.le_sqrt dist_nonneg (mul_nonneg (sq_nonneg _) (width_nonneg _))).mp ?_
  refine ((DiskClosed.closedBall ..).hull ?_ h)
  rintro _ ⟨_,f,rfl⟩
  refine Metric.mem_closedBall.mpr (Real.le_sqrt_of_sq_le ?_)
  rw [reading_eq, ← reread_const t.le (), dist_reread t.le Refines.const, shannon_const, sub_zero]
  exact mul_le_mul_of_nonneg_left (shannon_le_width _) (sq_nonneg _)

end Heat

theorem HeatLaw.of_prerequisites [Arena.Facts] [Arena.ReynoldsFact] [DigitBand.CropFacts]
    [AmbientSpace.AmbientFacts] : HeatLaw where
  heats_reading := Heat.heats_reading
  heats_step := Heat.heats_step
  heats_body := Heat.heats_body
  rawOn_reading := Heat.rawOn_reading
  rawOn_heats := Heat.rawOn_heats
  lower_rawOn := Heat.lower_rawOn
  embed_rawOn := Heat.embed_rawOn
  heats_dist := Heat.heats_dist
  caps_warmOn := Heat.caps_warmOn

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
