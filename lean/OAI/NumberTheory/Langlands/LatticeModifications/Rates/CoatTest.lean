module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.StationBand
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.WorkerSample

/-!
# Rehearsing prices

Paper 4, §36. High pricing:
using mixed bills for a reel.
The bills may be calculated at any nearby films.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates
open Real EN

variable {Leg : Type} {c : ClockData Leg}
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes} {G : Geo K}
  {h : Chassis c} {t : Tuner} {s : ℝ}

/-- The temperature contribution on one bank. -/
def Reel.Groups.only {R : Reel c} (g : R.Groups) (i : Option g.Color)
    (z : R.Temp) : R.Temp :=
  fun j => if g.group j = i then z j else 0

/-- Adequate substitute for pricing (energy discrepancy at the bill test duration). -/
def Mimes (m : Micro) (s u : ℝ) {L : Lab K} (x y : Echo G L) : Prop :=
  √(workerClock m) * dist (x.point (depth s u)) (y.point (depth s u)) ≤
    depth s u / pot s 0.003

lemma mimes_self (m : Micro) (s : ℝ) {u : ℝ} (hu : 0 ≤ u) {L : Lab K}
    (x : Echo G L) : Mimes m s u x x := by
  simp only [Mimes,dist_self,mul_zero]
  unfold depth
  positivity

namespace Setup

variable (f : Setup A t h s) (Q : Choir A G p)

abbrev energy (i : Option f.g.Color) : ℝ :=
  f.band.energy Q f.m f.g i

abbrev echo (T : f.R.Film h p) (i : Option f.g.Color) : Echo G (f.bank i) :=
  f.band.echo Q f.g T i

/-- Prices high and low via the mixed bill tests. In high pricing no
additional tolerance need be added to these claimed prices.
Use on films of actual (testable) samples. -/
def Rehearses (u H : ℝ) (P : f.R.Plan f.g) (F : f.R.Swatches h)
    (T : f.R.Film h p) (lo hi : ℝ) : Prop :=
  ∃ T' : f.R.Film h p, Reel.Reasonable T' (body s) ∧
    (∀ i, Mimes f.m s u (f.echo Q T i) (f.echo Q T' i)) ∧
    P.Allows f.m s u H F T' lo hi

lemma rehearses {u H lo hi : ℝ} {P : f.R.Plan f.g} {F : f.R.Swatches h}
    {T : f.R.Film h p} (hu : 0 ≤ u) (hT : Reel.Reasonable T (body s))
    (ha : P.Allows f.m s u H F T lo hi) :
    f.Rehearses Q u H P F T lo hi :=
  ⟨_, hT, fun _ => mimes_self _ _ hu _, ha⟩

/-- Squared magnitude of a temperature trial (in fee units). -/
def tempSq (z : f.R.Temp) : ℝ :=
  ∑ j, f.R.wt f.m j.1 * ((z j)^2 * log (Nat.card (f.band.label j)))

/-- Ensures the coat will block leakage of a given detector
echo y (at loss w). Only the early brush is needed. -/
def Repels (u H : ℝ) (P : f.R.Plan f.g) (F : f.R.Swatches h)
    (i : f.g.Color) (y : Echo G (f.bank (some i))) (w : ℝ) : Prop :=
  ∃ (T : f.R.Film h p) (x : f.R.Paint h p),
    Reel.Reasonable T (body s) ∧ Mimes f.m s u y (f.echo Q T (some i)) ∧
    x.Valid s (depth s u) T ∧ x.Ready s P.early F.early ∧
    ∃ a D : ℝ, 0 < a ∧ a ≤ cap s ^ 3 ∧ 0 < D ∧ D ≤ cap s ^ 3 * u ∧
      let z := a • f.g.only (some i) (P.coat i).t
      a * ((P.coat i).ell + u / cap s) + u / cap s + 2 * H +
        D * (w + (cap s)⁻¹) + f.tempSq z / (2*D) ≤
          x.bill f.m P.early z

end Setup

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
