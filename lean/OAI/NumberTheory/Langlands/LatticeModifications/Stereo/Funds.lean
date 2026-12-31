module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Ignition
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Credentials
public import OAI.NumberTheory.Langlands.UFrame.EpochBind

/-!
# Funds
Clinic-level prism for diary coverage and calibration data.
The optional extra wire-system index is for querying the same sticker
at a second (far) dossier.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter _root_.Topology Supply PIT Anchor Almanac Emission Cuisine.Tide
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I J : Type} {W : I → WireSys B.N} {U : UFrame I}

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape} {b : Banner l a}
    {r : I → Shipment}

def YieldRate (U : UFrame I) (L : Diary o b W r) (p : I → ℝ) (c : ℝ) :=
  Tendsto (fun j : L.r.Log => p j.1 / (L.r.site j).unit B.gears (r j.1).w)
    (L.during U).f (𝓝 c)

structure Liquid (D : Daylight S) (f : Face) (E : U.Epoch) (z : I → Badge → ℕ)
    (p : I → ℝ) (L : Diary o b W r) (n : Cradle l a) (μ : ℝ) : Prop where
  supports : n.Supports b
  crown : L.P.Crown (L.during U) n μ
  pays : ∃ c > 0, YieldRate U L p c
  ignite : Ignition D f L.P (fun j => z j.1) (E.left fun i => (L.r i).U)

namespace Career

variable {Y : I → WireSys B.N} (K : Career s U W) (M : Meeting S Y)

abbrev other (t : Sticker I) : Diary M.o M.b Y (K.note M.b.x M.b.z t) :=
  ⟨M.run, prospectus ..⟩

abbrev zoom := fun i => (K.tray i).badgeZoom


variable (D : Daylight S) (E : U.Epoch) (n : Cradle M.l M.a)
    (wide : Qty → Prop) (μ : Qty → ℝ)

def Funded :=
  ∀ t, K.Covers wide t →
    Liquid D K.f E K.zoom (K.stipend t) (K.other M t) n (μ t.fare)

variable {K M D E n wide μ}

theorem Funded.mono (h : K.Funded M D E n wide μ)
    {thin : Qty → Prop} (e : ∀ x, thin x → wide x) : K.Funded M D E n thin μ :=
  fun t c => h t ⟨e _ c.1,c.2⟩

end Career


end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
