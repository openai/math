module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Flotation
public import OAI.NumberTheory.Langlands.LatticeModifications.Prize
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Warming
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open CategoryTheory.Langlands

open Supply Terrain FieldSetup.Scope
open scoped Ac

set_option autoImplicit false

variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {o : Outpost B} {l : S.Scope o.p} {H : Fleet B.rates o.p}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
  {T : I → Terrain l y} {t : Terrain l y} {A : Badges} {z : I → Badge → ℕ}

theorem thaw [StarTensor o.C] [WindowTensor o.C]
    (gears : B.gears = H.gears S.chassis) (has : H.has o.vox)
    (warm : H.Warming (l := l) Quake.InSeason)
    {f : Face} (cl : Climate U f T t) (ft : Fits f t)
    (light : On U f A z) (ne : A.Nonempty)
    {k} (won : Prize o T t U z A k) :
    let r := land T t z
    let c := cap o T t z A
    HighWater U c (beacon c) k (r.Allows A) (r.Quay A) := by
  refine byLengths (fun _ _ _ h => h.1) won ?_
  dsimp only [cap]
  rw [gears]
  exact warm cl ft.inSeason light (fun _ => has) ne

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
