module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Beacon
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab

/-!
# A positive lift

Aperture lifting at even a pure earlier ray. The dial in a joint book
uses the left panel labeling (irrespective of which bank is earlier).
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade
open Supply FieldSetup Scope.Quake

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {q : l.Quake} (h : q.SoundWave) {f g : Face}

theorem dial_surface (m : Schedule S.clock) :
    (q.dial h g (m.paint g)).width = (surface h g m.color).width :=
  LinearMap.ext fun x => funext fun _ => by
    rw [width,dial_width,Schedule.paint,ClockData.bleed_tint]

/-- Gives both a lift of an arbitrary positive width and a single
interior lift for admittance of all interior prices (if f nonempty). -/
theorem Frames.float {a b} (r : Frames f a g b) {x} (hx : 0 < x) :
    ∃ v, (∀ i, 0 < v i) ∧ (surface h g b).width v =
      (surface h g b).width (f.extendTo g x) := by
  obtain ⟨T,pos,pol⟩ := r.lift
  refine ⟨T x,pos x hx,?_⟩
  have w := (r.keeps.includes h).equals x
  rw [Face.rx_extendTo] at w
  exact (funext fun _ => by rw [width,pol,width]).trans w.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
