module

public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vineyard.Fair
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Clear
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Booked
import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
# Calibration of a station

`Site`: geometry, arithmetic, but not asking recipe credentials.
`Prepared` adds global booking; `Open` also the rectangle property.

We will be able to work under these conditions (or variants),
and also to give actual deployments where they hold.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}

namespace Station

variable {U : UFrame I} (H : Station W U)

lemma nonemptyX : H.F.Nonempty :=
  ⟨_, H.θ.right.property⟩

lemma nonemptyY : H.G.Nonempty :=
  ⟨_, H.θ.left.property⟩

variable [VelocityKit.{0}]

abbrev plans := H.site.plans

structure Site (D : Daylight S) (r : Wall.Reservoir) : Prop where
  fair : H.site.Fair D r H.P.face
  viable : H.p.Viable
  attained : H.P.seat.sys.Attained
  apt : (H.p.patch I).Apt H.θ.pair.face H.P.face H.i
  ci : U.CI

structure Prepared (D : Daylight S) (r : Wall.Reservoir) : Prop extends H.Site D r where
  booked : H.P.Booked H.t H.θ 1 U {H.i.card} H.recd H.r

structure Open (D : Daylight S) (r : Wall.Reservoir) : Prop extends H.Prepared D r where
  punch : Pair.Illum.Punch (f := H.star) H.θ.pair U H.recd H.recipe H.σ.Wide

variable {H} {D : Daylight S} {r : Wall.Reservoir}

lemma Site.scene (h : H.Site D r) : H.P.Scene H.t H.θ 1 D :=
  ⟨h.fair.sky, h.viable, zero_lt_one⟩

lemma Site.fits (h : H.Site D r) {F : Face} (sub : F ⊆ H.θ.pair.face) :
    (H.p.patch I).Fits ⊤ F H.P.face H.i :=
  Theme.Patch.fits ⟨sub.trans h.apt.pal.1, h.apt.pal.2⟩
    (h.apt.valid.tempo _ (Finset.mem_singleton_self _)) h.apt.works

lemma Site.fitsX (h : H.Site D r) :
    (H.p.patch I).Fits ⊤ H.F H.P.face H.i :=
  h.fits Finset.subset_union_right

lemma Site.fitsY (h : H.Site D r) :
    (H.p.patch I).Fits ⊤ H.G H.P.face H.i :=
  h.fits Finset.subset_union_left

lemma Site.rank (h : H.Site D r) :
    H.p.RankDeck H.θ.pair.face {H.i.card} H.recd := by
  have ne : H.θ.pair.face.Nonempty := H.nonemptyX.mono Finset.subset_union_right
  have cover : H.θ.pair.face ⊆ H.i.card.shape := h.apt.pal.1
  exact {
    ne := ne
    under := {
      valid := h.apt.valid
      nonempty := Finset.singleton_nonempty _
      shape := fun _ ha => (Finset.mem_singleton.mp ha).symm ▸ ne.mono cover
      sub := fun _ ha => (Finset.mem_singleton.mp ha).symm ▸ h.apt.pal.2
    }
    covers := fun _ ha => (Finset.mem_singleton.mp ha).symm ▸ cover
    ok := h.apt.works }

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
