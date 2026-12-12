module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.HorizontalFrames
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.Recovery

/-!
# Energy bounds and recovery (*Arithmetic estimates* §9 L6)

For a camera disk realizing the transverse motion in moving coordinates:
an orbit in the pad, energy estimates, interpolation after restriction,
and recovery steps. Credit as in `Bill`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts

open Filter Set Metric
open scoped Topology Matrix.Norms.Frobenius Alphabet
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable {Ω I : Type}

open LimitStates
open MeasureTheory

/-- The opposite flag in a frame. -/
def negative [Fintype I] [DecidableEq I] (p : I → ℤ) (g : SchwarzBounds.Gauge I)
    (z : ℂ) : Tape ℂ I := push (g z).val (std (-p))

def sample (u : Ultrafilter Ω) (F : Ω → ℂ → Tape ℂ I) (z : Ω → ℂ) :=
  fuse u fun ω => F ω (z ω)

def OnDisk (u : Ultrafilter Ω) (z : Ω → ℂ) : Prop :=
  ∀ᶠ ω in u, z ω ∈ closedBall 0 1

section

variable [Digit] [Arena.Facts] {B : Batch Ω} {t : Therm} (S : Station B t)
  [Fintype I] [DecidableEq I]

/-- Orbit disk in moving coordinates for degree labeling p and frame family g. -/
def picture (p : I → ℤ) (g : Ω → SchwarzBounds.Gauge I) (ω : Ω) (z : ℂ) :
    ComplexState (B.arena ω) t I :=
  (StateSpace.cfamily fun i => S.W.raw (p i, -p i) ω).wire (g ω z).val

def shot (p : I → ℤ) (g : Ω → SchwarzBounds.Gauge I) (z : Ω → ℂ) : ComplexBandFamily B t I :=
  fun ω => picture S p g ω (z ω)

def unitScale (ω) := Real.sqrt (Real.log (S.K.height ω)) * t.width

variable [B.VanishingBatch] [∀ i, (B.arena i).Spry]

/-- Lip and cost in signal units. -/
structure InBudget (x : ∀ ω, ℂ → ComplexState (B.arena ω) t I) : Prop where
  lip : ∃ C : ℝ, ∀ᶠ ω in B.U,
    ∀ z ∈ closedBall 0 1, ∀ w ∈ closedBall 0 1,
      dist (x ω z) (x ω w) / unitScale S ω ≤
        Real.exp (C * S.K.height ω) * dist z w
  cost (T : ∀ ω, SurfaceEnergy.Form (ComplexState (B.arena ω) t I))
      (ht : ∀ ω, Vec.Appraisal (T ω)) :
    Tendsto (fun ω => S.K.height ω *
      ((∫ z in ball 0 1, (T ω).cost (x ω) z) / unitScale S ω ^ 2)) B.U (𝓝 0)

structure Budget (P : PairGauge) (p : I → ℤ) (g : Ω → SchwarzBounds.Gauge I) : Prop where
  picture_fit : InBudget S (picture S p g)
  after (D : Ω → Matrix I I ℂ) (h : ∀ᶠ ω in B.U, IsUnit (D ω)) :
    InBudget S fun ω z => (picture S p g ω z).wire (D ω)
  lowering (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ ω in B.U, ∀ z ∈ closedBall 0 1, ∀ i j : I, p i + 1 = p j →
      let a := SchwarzBounds.flat (g ω) z 1 i j
      let w := fun i => S.W.raw (p i, -p i) ω
      (S.K.height ω / Real.log (S.K.height ω)) *
        |‖a‖ ^ 2 * P.H (w i) (w j)| < ε

end

section

variable [Digit] [Arena.Facts] {B : Batch Ω} {t : Therm} (S : Station B t)
  [Fintype I] [DecidableEq I]

structure Split (p : I → ℤ) (g : Ω → SchwarzBounds.Gauge I) (F : Ω → ℂ → Tape ℂ I) : Prop where
  live (z) (hz : OnDisk B.U z) : (shot S p g z).Live
  inside (z) (hz : OnDisk B.U z) : S.Inside (shot S p g z).obj
  readings (z) (hz : OnDisk B.U z) : (shot S p g z).obj =
    S.face .plus (sample B.U F z) ⊔
    S.face .minus (sample B.U (fun ω => negative p (g ω)) z)

variable (ξ : Splits) (w : I → ℤ) (d : Ω → I → ℝ) (H : Ω → Region)

/-- Claim 9.5 conclusion. -/
def Projected (p : I → ℤ) (g : Ω → SchwarzBounds.Gauge I) : Prop :=
  FillsOn t.l t.u (fun _ => 1/2)
    (fun z => bracket d H (shot S p g z).obj)

def plusActive (F : Ω → ℂ → Tape ℂ I) (z : Ω → ℂ) :=
  bracket d H (front S ξ (sample B.U F z))

def minusActive (F : Ω → ℂ → Tape ℂ I) (z : Ω → ℂ) :=
  bracket d H (front S ξ (sample B.U F z)).conj

def active (F : Ω → ℂ → Tape ℂ I) :=
  plusActive S ξ d H F ⊔ minusActive S ξ d H F

def dormant (G : Tape (UltraGerm B.U ℂ) I) :=
  bracket d H (doubleUp (hold S ξ (move d G)))

/-- Assignment in lattice coordinates. `F` is given in *moving* coordinates. -/
def scenes (F : Ω → ℂ → Tape ℂ I) (G : Tape (UltraGerm B.U ℂ) I) (z : Ω → ℂ) :=
  (S.assignedFlags ξ).obj H (.two w (push (gauge B.U d) (sample B.U F z)) G)

structure Sound (x : (Ω → ℂ) → Obj B (fun ω => Labels ((H ω).all (I × Bool)))) : Prop where
  length (z z') (hz : OnDisk B.U z) (hz' : OnDisk B.U z') :
    (x z).length = (x z').length
  fills : FillsOn t.l t.u (fun _ => 1/2) x

structure Replay (p : I → ℤ) (g : Ω → SchwarzBounds.Gauge I)
    (F : Ω → ℂ → Tape ℂ I) (G : Tape (UltraGerm B.U ℂ) I) : Prop where
  isolate (z) (hz : OnDisk B.U z) :
    bracket d H (shot S p g z).obj ⊓ bracket d H (tip S ξ I) = plusActive S ξ d H F z
  join (z) (hz : OnDisk B.U z) :
    active S ξ d H F z ⊔ dormant S ξ d H G = scenes S ξ w d H F G z
  plus : Sound (t := t) H (plusActive S ξ d H F)
  minus : Sound (t := t) H (minusActive S ξ d H F)
  plus_minus : Sound (t := t) H (active S ξ d H F)
  all : Sound (t := t) H (scenes S ξ w d H F G)

end

section

variable [Digit] [Arena.Facts] {B : Batch Ω} [B.VanishingBatch] [∀ i, (B.arena i).Spry]

variable {t : Therm} (S : Station B t)
  [Fintype I] [DecidableEq I]

structure Playback (P : PairGauge) (ξ : Splits)
    (p : I → ℤ) (g : Ω → SchwarzBounds.Gauge I) (F : Ω → ℂ → Tape ℂ I) : Prop where
  budget : Budget S P p g
  split : Split S p g F
  transmit {w d H} (hd : ComparableFrames S.K w d) {M} (hw : InScale M w)
    (wid : Wide B S.N M H) (fin : B.Narrow (fun ω => Word (H ω))) :
    Projected S d H p g ∧
    ∀ {G}, Fits S.N G → Replay S ξ w d H p g F G

end

class Projection : Prop extends Arena.Facts where
  play [Digit] {Ω} {B : Batch Ω} [B.VanishingBatch] [∀ i, (B.arena i).Spry]
      {t} {S : Station B t} {P σ} (h : S.Pitched P σ) (m : Vec.Matches P)
      {ξ} (gen : Generic S.K S.N S.W ξ)
      {I : Type} [Fintype I] [DecidableEq I]
      {p : I → ℤ} {g F} (range : InScale S.N p) (c : Camera B.U F p g) :
    Playback S P ξ p g F

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts
