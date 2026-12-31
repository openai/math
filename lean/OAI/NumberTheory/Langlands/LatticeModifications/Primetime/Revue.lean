module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.House.Booster
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Billing
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Signal

/-!
# Revue

Activating Lease.Signal (paid actual Booster resolution).
Given the stationary letter of agreement, duty and the Ground
Preview law, use the chosen donor Slot with Encore.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

open ArithmeticIntersections Arith Solo Anchor Supply ArithmeticShtukas Choreo Filter Lease

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [VelocityKit.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable (P : Stay W) {a : S.QuakeShape}
  (t : Terrain P.l (fun _ => a))
  (θ : Tune P.l a)
  (j : ℚ) (pol : P.act.Polished)
  (k : Shade P pol) (D : Daylight S)
  {x : Lander.Tape (shadehut P pol k).plate P.out.vox}
  (sx : x.Slot (W.fleet P.p))
  (o : Bool → P.seat.Opals) (z : Zoom θ.pair (Plaque S))

abbrev house {I : Type} (V : UFrame I) (w : I → ℝ) : House P.l a V :=
  ⟨P.face, t, w⟩

/-- Preview guarantee for actual Ground payments at this station. -/
def Crowds : Prop :=
  ∀ {I : Type} (V : UFrame I) (w : I → ℝ),
    (house P t V w).Audience (u := shadehut P pol k) sx D θ j z (beams (P := P.pulp t) pol o)

variable {P t θ j pol k D sx o z}
variable [Reamp.{0}]
variable [PIT.OpenWater] [PIT.Bare.Hand] [PIT.HarborCore]
  [AirAPI] [Cuisine.Tide.Coast] [Cuisine.Pot]

theorem signal
    (law : Cuisine.Terminus.Whistle)
    (duty : (P.pulp t).Duty pol)
    (pos : 0 < j)
    (agr : Agreement P t θ j pol o z)
    (smooth : z.Smooth)
    (encore : Encore D (shadehut P pol k) sx)
    (crowd : Crowds P t θ j pol k D sx o z) :
    Lease.Signal P t θ j pol k D o z := by
  intro I V w ci warm
  let A := house P t V w
  -- Any CI reruns with guaranteed preview (generalize J also for elab cost).
  suffices ∀ (J : I → UFrame ℕ) [∀ i, (J i).CI],
      ((A.ep J).OnAir D θ → (A.ep J).Reunion D sx θ j →
        A.Looks (u := shadehut P pol k) sx D θ j z (beams (P := P.pulp t) pol o) J) →
      LampTest P t θ j pol k D o z (V.bind J) (w ∘ Sigma.fst) from
    ⟨_, this (fun _ => .omega) (House.booster (crowd V w))⟩
  intro J _ looks
  unfold LampTest
  dsimp only
  intro air _ r high room
  change (A.ep J).OnAir D θ at air
  have bill : Billable (P := P.pulp t) pol o z := {
    sound := room.sound
    aperture := agr.apertures
    subset := air.sky.sub
    stairs i := by
      obtain ⟨_,price⟩ := agr.stairs i
      exact ⟨_,_,le_rfl,price⟩
  }
  have pay := encore air pos
  have s := House.server sx pos (r := r) (z := z) agr.hi air pay high
  have venue := soundstage room.ready
  let reruns := A.chapters (u := shadehut P pol k) sx D θ j J
  have h := Billable.shows (V := V) (w := w) (J := J) bill (r := r) (k := reruns)
    (looks air pay) venue duty warm s
  have a := h.air
  exact treaty_of_onAir law room smooth a

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
