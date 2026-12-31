module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Slip
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Warming
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Thaw
import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Across
import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sampler.Tests

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open CategoryTheory.Langlands

open AssayRun OZero PressureRoots Filter FieldSetup.Scope

set_option autoImplicit false

variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape} {I : Type}
variable (L : Loupe I) (f : Supply.Face)
variable (T : I → Terrain l y) (t : Terrain l y) (A : Badges)
variable (k : ∀ i, o.Cuts S (L.letters A i))

local notation "r" => Terrain.land T t L.zoom
local notation "c" => Terrain.cap o T t L.zoom A

private theorem reaches {b : Bank} (h : Landfall L T t A b) :
    Reaches L.frame c ((r).Allows A) ((r).Quay A) (atShore L T t A b) := by
  intro n
  obtain ⟨s,tight,covers⟩ := h.reanchors.covers n
  obtain ⟨m,fits⟩ := h.reanchors.fits s
  refine ⟨m,⟨s,tight⟩,?_⟩
  filter_upwards [covers,h.stable] with i hi stable x hx
  have hx' : ⟨i,x⟩ ∈ b.tier (r) A n := by
    refine ⟨hx.1,fun z => ?_⟩
    cases b
    · exact hx.2 z _
    · exact ⟨true,hx.2 z true⟩
    · exact hx.2 z
  obtain ⟨u,g,hu⟩ := hi x hx'
  exact ⟨u,(fits hu).1,hu,stable x u g⟩

variable {L f T t A k}

private theorem cal {σ : Sampler o.vox l y} (h : σ.Valid) (v : (r).Valid L.frame A) :
    Calibrates L.frame c ((r).Allows A) (finiteHelm L T t A σ) := by
  intro n ε hε
  filter_upwards [h v n ε hε] with i hi x hx w u d up le long
  have sub : (A.withZoom (L.zoom i)).forget.slots ⊆ A.slots :=
    (congrArg Badges.slots (Badges.forget_withZoom ..)).subset
  have hm := hi sub x ((Terrain.land_allows ..).mp hx)
    w u u (up.trans_le le) up le le_rfl d long
  rw [max_eq_left up.le, ← Terrain.prize_mass o T t] at hm
  exact hm

theorem certify [StarTensor o.C] [WindowTensor o.C] {H : Fleet B.rates o.p}
    (gears : B.gears = H.gears S.chassis) (has : H.has o.vox)
    (warm : H.Warming (l := l) Quake.InSeason) (v : Verdict L f T t A k) :
    Slip L f T t A k :=
  let recedes := thaw gears has warm v.climate v.fits (v.calibrated.on v.sub) v.nonempty v.prize
  { verdict := v
    tests := fun _ h => h.tests v.valid v.prize
    recession := recedes
    finite := fun _ _ h land => across recedes (cal h v.valid) (reaches _ _ _ _ land) }

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
