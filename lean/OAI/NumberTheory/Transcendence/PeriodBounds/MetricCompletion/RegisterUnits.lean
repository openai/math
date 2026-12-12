module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.StabilizationTests

/-!
# Readings in page units

`OldUnits` is the pin of translated readings (assembly premise).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel
open scoped Alphabet

/-- Formula in the old layer with arbitrary starting top. -/
class OldUnits : Prop where
  paint [OperatorBounds] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [NegligiblePermutation]
    [∀ A, WSpace (Dome F.C F.Bin A)] [PreservesInterpolation (Dome F.C F.Bin)]
    (r : F.Record) (n : ℕ)
    {X Y : Type} [Alphabet X] (f : X → Y) {l t : ℝ} (h : l ≤ t) :
    F.Paint n (fun j => F.meter n f (F.bottom j) l t)
      (r.embed (r.A.shift (r.A.read f (t-l)) l))

namespace ThermalInput

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [NegligiblePermutation]
variable (n : ℕ) {X Y Z W : Type} [Alphabet X] {b l t : ℝ}

lemma dist_meter_sq {f : X → Y} {g : X → Z} (h : Refines f g)
    {l' t' : ℝ} (hl : b ≤ l) (ht : l ≤ t) (hl' : b ≤ l') (ht' : l' ≤ t') :
    dist (F.meter n f b l t) (F.meter n g b l' t') ^ 2 =
      F.unit n ^ 2 * ((t - t') ^ 2 * shannon g +
        (t - l') ^ 2 * (shannon f - shannon g) + (l - l') ^ 2 * (width X - shannon f)) := by
  rw [meter, meter, F.skein.dist_read_read_sq _ h (F.k_mono hl) (F.k_mono ht)
    (F.k_mono hl') (F.k_mono ht'), unit_sq, show (F.sites n).v = 2^n from rfl]
  ring

lemma meter_diag (f : X → Y) (ht : b ≤ t) :
    F.meter n f b t t = F.flask n X b t :=
  F.skein.read_diag (F.sites n) f (F.k_mono ht)

lemma dist_meter_flask_sq (f : X → Y) {s : ℝ}
    (hl : b ≤ l) (ht : l ≤ t) (hs : b ≤ s) :
    dist (F.meter n f b l t) (F.flask n X b s) ^ 2 =
      F.unit n ^ 2 * ((t - s) ^ 2 * shannon f + (l - s) ^ 2 * (width X - shannon f)) := by
  rw [← F.meter_diag n f hs, dist_meter_sq _ _ (.refl f) hl ht hs le_rfl]
  ring

variable (X) in
lemma meter_id (hl : b ≤ l) (ht : l ≤ t) :
    F.meter n (@id X) b l t = F.flask n X b t :=
  F.skein.read_id (F.sites n) X (F.k_mono hl) (F.k_mono ht)

lemma meter_pair [Alphabet Z] (f : X → Y) (g : Z → W) (hl : b ≤ l) (ht : l ≤ t) :
    F.meter n (Prod.map f g) b l t =
      run (F.zipG n X Z) (F.meter n f b l t ⊠ F.meter n g b l t) :=
  F.skein.read_pair (F.sites n) f g (F.k_mono hl) (F.k_mono ht)

lemma map_meter [Alphabet Y] (e : X ≃ Y) (f : X → Z) (hl : b ≤ l) (ht : l ≤ t) :
    run (F.mapG n e) (F.meter n f b l t) = F.meter n (f ∘ e.symm) b l t :=
  F.skein.run_read (F.sites n) e f (F.k_mono hl) (F.k_mono ht)

lemma next_meter (f : X → Y) (hl : b ≤ l) (ht : l ≤ t) :
    run (F.nextG n X) (F.meter n f b l t ⊠ F.meter n f b l t) = F.meter (n+1) f b l t :=
  F.skein.read_double (F.sites n) (F.sites (n+1)) f (pageDouble F.B n)
    (F.k_mono hl) (F.k_mono ht)

variable [∀ A, WSpace (Dome F.C F.Bin A)] [PreservesInterpolation (Dome F.C F.Bin)]
variable {F}

lemma Record.paint_shift_read [OldUnits] (r : F.Record) (f : X → Y) (h : l ≤ t) :
    F.Paint n (fun j => F.meter n f (F.bottom j) l t)
      (r.embed (r.A.shift (r.A.read f (t-l)) l)) :=
  OldUnits.paint F r n f h

end ThermalInput

end OAI.NumberTheory.Transcendence.PeriodBounds
