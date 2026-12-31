module

public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup.Low
public import OAI.NumberTheory.Langlands.LatticeModifications.Slam.Tablet
import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Activation

/-!
# Polished palettes give access on any hydrated face

The Trip used for Silver can even be on a different (e.g. thinner) face.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup

open ArithmeticIntersections Arith Supply _root_.Filter Solo

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {R : Type}

open Slam Moray

variable {L : Lineup W R} {h : Face} {s : Slate S}

omit [VelocityKit] in
lemma Ready.slateFits (r : L.Ready) (d : R)
    (pol : Polished s L.a (L.donor d).p) : Terrain.Fits h (L.t s.X d) :=
  r.fits d fun i _ => pol.dye i

theorem Ready.slatePack (r : L.Ready) (d : R)
    (pol : Polished s L.a (L.donor d).p) (ne : h.Nonempty) :
    ((L.pack h s.X).pulp d).Fits := by
  refine ⟨ne, r.slateFits d pol, rfl, ?_⟩
  intro i _
  change (L.t s.X d).sched.relative i - (L.t s.X d).sched.relative i =
    S.clock.shift 0 0
  rw [sub_self]
  funext j
  rcases j with ⟨(_|_),_⟩ <;> exact (zero_add (0:ℝ)).symm

/-- Only hydration is necessary for viability (through Pack.diplomatic).
No sensing, nor even the unary-extension condition, at the wider roster. -/
theorem Ready.slateSent (r : L.Ready)
    (pol : ∀ d : R, Polished s L.a (L.donor d).p)
    (ne : h.Nonempty) (hydr : L.Hydrated h s.X) :
    (L.pack h s.X).Sent :=
  ⟨hydr, fun d => r.slatePack d (pol d) ne⟩

omit [VelocityKit] in
theorem Ready.slateCove (r : L.Ready) (d : R)
    (pol : Polished s L.a (L.donor d).p) (j : ℕ) :
    Cove (L.g d) (Set.range s.X) (L.t s.X d) (s.G j) j := by
  refine ⟨r.slateFits d pol, pol.slots j, rfl, ⟨pol.compact, ?_⟩,
    fun _ _ => Set.mem_range_self _⟩
  rintro _ ⟨i, rfl⟩
  exact pol.dye i

end OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup
