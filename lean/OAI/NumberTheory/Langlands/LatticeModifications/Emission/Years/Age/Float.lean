module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Replay
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Burst
public import OAI.NumberTheory.Langlands.LatticeModifications.Switchgear
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock

/-!
# Setup and launches at dawn
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Emission.Years.Age

open _root_.CategoryTheory PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {U : UFrame I}
variable {x : Years K T} {p : x.Buttons} {s : ℕ → ℕ}
variable {m : T.Records} {F : Face} {d : Deck U}
variable (a : x.Age U p s d F m)
include a

theorem dock : Bare.Dock (m.station U F) (x.lamp m) :=
  ⟨a.aboard,fun _ => (a.lamp _).dark,fun _ => (a.lamp _).factor⟩

theorem burst {w : Qty} (sun : F.Sunray w) :
    (x.axis p s m w).Burst w.path (x.edict m U F) (fun _ => True) :=
  ((a.sun w sun).backs a.decks.growing).burst
    (a.stocks.axis_stocks _ a.sound a.decks _)
    (fun _ e => by cases e)
    (fun e => (e rfl).elim)

theorem rise [Forge.BurstLaw] : (x.edict m U F).Rise := by
  refine Forge.Surges.rise ?_ a.basic
  intro z hz
  let w := F.extend z
  have white : F.White w := by
    apply F.plainHead_valid.live_of_pos (a := 0) (F.supports_extend z)
    change F.cone.Pos (Lab.qr (F.pack (F.extend z)))
    rwa [F.pack_extend]
  have sun : F.Sunray w := by
    refine ⟨white.supports,white.nonneg,fun e => ?_⟩
    obtain ⟨c,hc⟩ := a.nonempty
    obtain ⟨j,pos⟩ := white.positive _ (Finset.mem_image_of_mem _ hc)
    simp [e] at pos
  refine ⟨_,_,a.burst sun,?_⟩
  change F.pack ((1:ℚ) • F.extend z) = _
  rw [one_smul,F.pack_extend]

variable [Serre.Available.{0}]

theorem setup : ((x.stage U).bill F m).Setup where
  station := rfl
  roles := a.scenery.roles_disjoint
  regions := a.scenery.region_disjoint
  guard := rfl
  grown := Hedge.good _
  stamp := a.scenery.final a.decks

theorem exterior : ((x.stage U).bill F m).Exterior :=
  a.roomy.region

theorem clearView [Bare.Hand] :
    ((x.stage U).bill F m).ClearView (x.viewer m) :=
  ⟨a.aboard,a.dock.depth,a.dock.factor,
    fun _ w => Bare.Hand.bounded a.dock w.swarm,rfl⟩

end Emission.Years.Age

end OAI.NumberTheory.Langlands.LatticeModifications
