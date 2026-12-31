module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flume
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Aquifer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Supply
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Runs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.AirDay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateAPI
public import OAI.NumberTheory.Langlands.Runway
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Alights
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Altitude

/-!
# Shape-level lantern law
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Ordnance AG Space GD

section
variable {R : Roster} (S : Shape R) [ChowBM R.k] [Biv (Space R.k)]
  [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]

def Shape.LanternLaw : Prop :=
  ∃ m : ℕ, ∀ {A : Ordnance S}, m ≤ A.floor → A.Forge → A.Armed →
    ∀ {ν}, A.D.Balanced ν →
    ∀ {F : FieldOver R.toGround} {C : Scene S F} {t} (h : A.Active C t) (X : A.Rig)
      (k : X.M.Calibrated X.r t C),
    Keeper h k ((A.belt ν).crop X) (A.D.weight ν)

open Shape Sampling Crewed

variable [ChartedAPI R.k] [TileAPI R.k] [AreaAPI R] [PlateauAPI R]
  [RunsAPI R] [R.Basis] [FlatBasic R.k] [Slick R.k] [ChartChowAPI R.k]
  [MeadowQP R.toGround] [AirAPI S] [LandAPI S] [ClimateAPI S] [DeltaAPI R.toGround]

lemma Shape.lantern [S.OrbitLaw] [RateAPI S] [Ordinary R] [RippleAPI.{0}] : S.LanternLaw := by
  obtain ⟨m,a⟩ := S.altitude
  use m
  intro A high forge armed ν bal F C t h X k
  have := forge.nz X
  obtain ⟨skill,service,emp⟩ := Ordinary.powered (R := R)
  refine supply h k (forge.minted bal X) ?_
    (armed.policy.day X) (a _ (le_trans high X.high))
    (RateAPI.root X.r X.nice.layer bal)
    (Model.Flows.deck_rain (forge.skiff X).flows (PlateauAPI.deck X.nice.toValid))
    (emp h X k) (fun d s => Ordinary.legible h X k s d)
  intro x min
  rw [Layer.fdim, X.O.overhead_eq, HasDim, dimBound_natCast]
  exact_mod_cast X.nice.climate.pure_sp X.nice.pure x min

end

open Flume Filter

lemma Reservoir.Aquifer.alights [Flume] (q : Reservoir.Aquifer)
    (forge : ∀ {R : Roster} {S : Shape R} {A : Ordnance S} {ν L},
      q.claim ν L → A.Forge ∧ L = A.belt ν)
    (lantern : ∀ {R : Roster} (S : Shape R), S.LanternLaw) :
    ∀ᶠ r in q.full, r.Alights := by
  filter_upwards [q.fits, q.high (fun S => (lantern S).choose)] with r fit high
  intro R S A ν e he F C t h X
  obtain ⟨f,eq⟩ := forge (fit.takes he)
  rw [eq]
  exact (lantern S).choose_spec ((high S).trans (fit.high he)) f e.armed
    (fit.average he).toBalanced h X _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
