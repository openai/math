module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Dues
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Drive
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedRoom

/-!
# Stability of Snow and continuity of fees under speed perturbation

Strict room inequalities in the peak width condition persist with
the *same* aperture/colors. Not a homogeneous shrinkage argument:
width persists at a *fixed* aperture as velocities vary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open Filter _root_.Topology
open Supply Mandate

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y} {j : ℚ} {x : Col → ℚ}

open ClockData.PeakWidth

lemma Snow.nearby (h : Snow P j x) (g : P.Good) :
    ∀ᶠ w in 𝓝 P.s.w, Snow (P.drive w) j x := by
  let a := hue P j x
  obtain ⟨pos,hx,hy,r⟩ := (PeakRent.standard_wide_iff g.sane P.fuel a).mp h.wide
  have fuel (z : ℝ) (hz : ap a < P.fuel * z) :
      ∀ᶠ w in 𝓝 P.s.w, ap a < (P.drive w).fuel * z :=
    (isOpen_lt continuous_const (P.fuel_drive.mul continuous_const)).mem_nhds hz
  have room : ∀ᶠ w in 𝓝 P.s.w, ∀ i,
      2 * ap a < P.s.gap (total a) i * w i :=
    eventually_all.mpr fun i =>
      (isOpen_lt continuous_const
        (continuous_const.mul (continuous_apply i))).mem_nhds (r i)
  filter_upwards [fuel _ hx, fuel _ hy, room, g.sane.native.has_room] with w hx' hy' r' hw
  have s : (P.drive w).s.Sane := ⟨g.sane.diff,g.sane.ordinary,hw⟩
  exact ⟨h.white, (PeakRent.standard_wide_iff s _ a).mpr ⟨pos,hx',hy',r'⟩⟩

lemma fee_cont (pos : ∀ i, 0 < P.s.w i) (j : ℚ) (x : Col → ℚ) (m : Worth.Mask S) :
    ContinuousAt (fun w => fee (P.drive w) j x m) P.s.w :=
  continuousAt_const.mul <| S.clock.contact_speed_cont pos
    (S.clock.signed (S.clock.span (P.polar P.F (fun i => (x i : ℝ))))) j

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
