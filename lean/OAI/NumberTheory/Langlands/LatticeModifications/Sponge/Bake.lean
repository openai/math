module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Furnace
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Active
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tandem
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Weave
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Advance
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest

/-! Meeting the mask and assay-length hypotheses on a patch. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open ArithmeticIntersections Arith ArithmeticShtukas Choreo PIT Supply Cuisine Solo Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Reamp.{0}] [Serre.Available.{0}] {W : Palace S} {D : Daylight S}
variable {P : Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {g : Tune P.l a} {I : Type} {U : UFrame I} {m : (P.seat.script.theme I).Records}
  {r : Recipe U ((P.seat.years I).lamp m) (Worth.Mask S)} {d : Iris.Dealer S}
  {C : Worth.Patch S}

theorem bake (scene : P.Scene t g 1 D) (cov : d.Coverage) (h : Rainbow t g)
    (cal : Calories (m.station U g.pair.fy) ((P.seat.years I).lamp m)
      (fun y => S.clock.lenRR 0
        (S.clock.bleed (t.sched.paint g.pair.fy (fun i => (y i : ℝ)))) / P.vol))
    (roast : ∀ {x y z q cost}, Strike d t g x y (C.crop z) q cost →
      PG (m.station U g.pair.face) r z {g.pair.x} {g.pair.y} x y q cost) :
    Bonfire (m.station U g.pair.face) r (g.high 1) C.area
      (S.clock.kappa P.offset g.w) := by
  refine furnace C.crop ?_ scene.sky cov h ?_ roast
  · intro δ pos Ω
    have s := Mask.eventually_tiny.mp (Iris.Hill.eventually_narrow pos) Ω
    filter_upwards [(Mask.eventually_bits Ω).mp s] with π p z hz
    exact (p z hz).sub (C.crop_le z)
  · intro _ _ _ _ beat
    obtain ⟨_,_,b⟩ := beat.right
    have good := (scene.sky.sound_high scene.pos).good
    exact (cal.worthy.price ((onSlots_restart U m good.fy).swell b)).trans (one_mul _)

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
