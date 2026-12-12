/-
This extends the cusp comparison argument for thermal activation in
*Arithmetic estimates* §F and *p-adic Schanuel* appendix.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Paths

/-!
# Higher-coordinate shifting

Hedge for “any coordinate” in L11515, also for refinement.
Also allows the state being flowed to be outside
the parallel set in the nonincrease assertion.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena Filter
open scoped unitInterval NNReal Topology

open GateCosts
open scoped Alphabet

namespace CuspComparison

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
  (n : ℕ) (X : Type) [Alphabet X]

/-- Whole page balanced coordinates at this replica stage.
Even allowed to vary with bottom index. -/
abbrev Slide := F.J → Compression.Cuts (F.sites n).scale X

variable {F n X}

/-- Base ray for our end. Also other starting temperatures. -/
def Shot (c : Slide F n X) (l : ℝ) (r : Ray (F.room (F.old X))) : Prop :=
  ∀ s : ℝ≥0,
    F.Paint n (fun j => F.skein.sample (c j) (F.k * F.bottom j)
      (F.k * l) (F.k * (l + s))) (r s)

def Records (c : Slide F n X) {Y : Type} (f : X → Y) : Prop :=
  ∀ᶠ j in (F.u : Filter F.J),
    ∃ d : ∀ i, (c j i).K → Site F n i → Y,
      Agree (stackKey F n f) (fun i x => d i ((c j i).key x))

/-- Lower cap in actual parallel set. -/
def LowerHere (x : F.room (F.old X)) (l : ℝ) : Prop :=
  ∃ a : F.A X, F.R.embed a = x ∧ Lower l a

variable (F) in
def flash {Q : Type} [Finite Q] [Nonempty Q] [F.Admit Q]
    (p : X → Q → ℂ) (u : ℝ) (x : F.room (F.old X)) : ℝ := by
  classical
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Q
  exact (optic F X Q 0).fee (x ⊠ frost F Q u) (choir F X Q 0 p)

structure Panorama (c : Slide F n X) : Prop where
  shots (l : ℝ) : ∃! r, Shot c l r
  anchor {l r} (h : Shot c l r) (s : ℝ≥0) :
    r 0 = F.beam X l ∧ r s ∈ (F.beamLine X).parallel ∧
    TapUp (black F n X) (r s) l
  same {l r l' r'} (h : Shot c l r) (g : Shot c l' r') (s : ℝ≥0) (x) :
    r.flow s x = r'.flow s x
  records {l r} (h : Shot c l r) (s : ℝ≥0)
    {Y : Type} {f : X → Y} (hf : Records c f) :
    Up (black F n X) (r s) (fun _ a => Shows (l+s) a (stackKey F n f))
  stays {l r} (h : Shot c l r) (s : ℝ≥0) (x) :
    x ∈ (F.beamLine X).parallel → r.flow s x ∈ (F.beamLine X).parallel
  lower {l r} (h : Shot c l r) (s : ℝ≥0) (x) (t) :
    LowerHere x t → LowerHere (r.flow s x) t
  still {l r} (h : Shot c l r) (s : ℝ≥0) (x u)
    {Q : Type} [Finite Q] [Nonempty Q] [F.Admit Q] (p : X → Q → ℂ) :
    flash F p u (r.flow s x) ≤ flash F p u x
  rise {l r} (h : Shot c l r) (s : ℝ≥0) (x u)
    {Q : Type} [Finite Q] [Nonempty Q] [F.Admit Q]
    {Y : Type} {f : X → Y} (hf : Records c f)
    {p : X → Q → ℂ} (hp : Refines f p) :
    flash F p (u+s) (r.flow s x) ≤ flash F p u x
  -- broader hedge: phase gate also at that stage (fixed ghost), can use
  -- arbitrary cloud blocks with bounded drift.
  side {l r} (h : Shot c l r) (s : ℝ≥0) (x u)
    {Y : Track F} (d : Cart n Y) (y : F.room d.reel) (i : Ice d y u)
    (g : ∀ j i, F.page n X i → OAI.NumberTheory.Transcendence.Schanuel.ComplexGL (Y j i)) (b : ℝ) :
    let a := (black F n X).pair d
    let w : FourierGates (fun j => F.page n X ◇ Y j) := fun j => Tube.blocks (g j)
    GateCosts.Ceiling w n b → a.Usable w ∧ a.fee (r.flow s x ⊠ y) w ≤ a.fee (x ⊠ y) w

section
variable (F n X) (m : ℕ) {Z K : Type} [Alphabet Z]

abbrev fromStatistic (e : ∀ i, F.page m Z i ≃ F.page n X i) (g : Z → K) :
    Slide F n X :=
  fun _ i => (TemperatureCalibration.book (F.sites m) g i).pre (e i).symm

end

variable (F n X)
structure ModelSequence : Prop where
  panorama (c : Slide F n X) : Panorama c
  grouped (m : ℕ) {Z K : Type} [Alphabet Z]
    (e : ∀ i, F.page m Z i ≃ F.page n X i) (g : Z → K) :
    let c := fromStatistic F n X m e g
    (∀ {l r}, Shot c l r → ∀ s : ℝ≥0,
       F.Paint n (fun j => run (AdmissibleGate.perm e)
         (F.meter m g (F.bottom j) l (l + s))) (r s)) ∧
    (∀ {Y : Type} (f : X → Y), (∀ i, Refines (stackKey F m g i)
      (stackKey F n f i ∘ (e i))) → Records c f)
  standard {K : Type} (f : X → K) :
    Shot (F := F) (n := n) (fun _ => TemperatureCalibration.book (F.sites n) f) 0
      ((F.A.readRay f).map F.R.toRecord.isometry_embed) ∧
    Records (F := F) (n := n) (fun _ => TemperatureCalibration.book (F.sites n) f) f

structure Camera : Prop where
 robust [OriginalSpaceLaws] [Digit] {α : Type} (U : Filter α)
    (G : α → ThermalInput) [∀ i, (G i).Policy] [∀ i, Fact (FlagTests.FlagTemplateLaws (G i).C)]
    (Z Q : α → Type) [∀ i, Alphabet (Z i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, (G i).Admit (Q i)]
    (p : ∀ i, Z i → Q i → ℂ) (u : ℝ)
    (x y : ∀ i, (G i).room ((G i).old (Z i))) :
    let R (t : α → ℝ) := Tendsto (fun i => t i / √(Real.log (G i).k)) U (𝓝 0)
    R (fun i => dist (x i) (y i)) →
    R (fun i => flash (G i) (p i) u (x i)) →
    R (fun i => flash (G i) (p i) u (y i))
 films : ∀ [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature]
   (n : ℕ) (X : Type) [Alphabet X], ModelSequence F n X

end CuspComparison
end OAI.NumberTheory.Transcendence.PeriodBounds
