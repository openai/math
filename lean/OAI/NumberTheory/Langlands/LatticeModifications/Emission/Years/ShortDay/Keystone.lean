module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.ShortDay.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ribbon

/-!
# Keystone (compare `Age.Crest`)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT Filter

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
variable {d : Deck U} {F : Face} {m : T.Records}
namespace ShortDay
variable (h : x.ShortDay U p s d F m)
include h

theorem dock : Bare.Dock (m.station U F) (x.lamp m) :=
  ⟨h.aboard,fun _ => (h.lamp _).dark,fun _ => (h.lamp _).factor⟩

section
variable [Serre.Available.{0}]

theorem setup : ((x.stage U).bill F m).Setup where
  station := rfl
  roles := h.scenery.roles_disjoint
  regions := h.scenery.region_disjoint
  guard := rfl
  grown := Hedge.good _
  stamp := h.scenery.final h.decks

theorem exterior : ((x.stage U).bill F m).Exterior :=
  h.roomy.region

theorem clearView [Bare.Hand] :
    ((x.stage U).bill F m).ClearView (x.viewer m) :=
  ⟨h.aboard,h.dock.depth,h.dock.factor,
    fun _ w => Bare.Hand.bounded h.dock w.swarm,rfl⟩

end

variable [Bare.Hand] [OpenWater]

theorem keystone :
    Keystone (x.edict m U F) (bareOffice F (x.viewer m)) := by
  have reg := (Bare.Hand.ready (v := x.viewer m) h.dock).fluent.regular
  refine ⟨h.basic, rfl, ?_, h.rise, h.aboard, h.floor, reg, ?_,
    h.aboard.sail.basisApproval _ rfl _ h.basic.heading reg, Office.approves_orders⟩
  · intro v w i j hv hw e
    refine ⟨funext fun c => ?_, Subsingleton.elim _ _⟩
    by_cases hc : c ∈ F
    · exact congrFun e ⟨c,hc⟩
    rw [hv c hc, hw c hc]
  · refine ⟨F.extend 1, fun t ht => ?_⟩
    have pos : F.White (t • (F.extend (1 : F → ℚ))) := by
      rw [← map_smul]
      apply F.plainHead_valid.live_of_pos (a := 0) (F.supports_extend _)
      change F.cone.Pos (Lab.qr (F.pack _))
      rw [F.pack_extend]
      intro i
      change 0 < (↑(t * 1 : ℚ):ℝ)
      positivity
    exact ⟨pos, reg.anti (a := 0) (b := 0) pos pos trivial false⟩
