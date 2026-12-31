module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.DayAbacus
public import OAI.NumberTheory.Langlands.LatticeModifications.FaceTime
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift

/-!
# Canonical abacus retake
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Emission.Years

open Supply PIT Probe

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I}

/-- Full-price line abacus anchor at a station, canonical year by year. -/
def anchor (x : Years K S) (p : x.Buttons) (s : ℕ → ℕ)
    (F : Face) (m : S.Records) :
    Abacus (x.machine m) Idle (Line ℚ (F.degrees s)) :=
  ⟨x.scenery.stamp m F, (x.wheel p s m F F).ruler⟩

variable {U : UFrame I} {x : Years K S} {m : S.Records} {F : Face}
variable {p : x.Buttons} {s : ℕ → ℕ}

section
variable {σ : Type} [Finite σ] [Encodable σ]

def beacon (x : Years K S) (p : x.Buttons) (L : Daylot σ) (F : Face) (m : S.Records) :
    Abacus (x.machine m) Idle (Line ℚ L.degree) :=
  ⟨x.scenery.stamp m F, (x.drum p m L F).ruler⟩

theorem Age.beacon [Serre.Available.{0}] [Forge.DialLaw]
    {d : Deck U} (a : x.Age U p s d F m) {L : Daylot σ} (g : L.Ok F s) :
    (x.beacon p L F m).Valid ((x.stage U).bill F m) (L.stencil F) 1 (.id _) :=
  (a.drum_ready g).valid a a.atMark

theorem beacon_pull (L : Daylot σ) {J : Type} (f : J → I) :
    (x.pull f).beacon (fun j => p (f j)) L F (fun j => m (f j)) =
      (x.beacon p L F m).retake f := by
  unfold beacon Abacus.retake
  congr 1
  change (Ruler.mk _ _) = Ruler.mk _ _
  congr 1
  funext a
  change _ = ((x.drum p m L F).ruler.tag a).retake f
  rw [Floatwheel.tag_net, Atlas.tag_net]
  rfl

end

theorem Age.anchor [Serre.Available.{0}] [Forge.DialLaw]
    {d : Deck U} (a : x.Age U p s d F m) :
    (x.anchor p s F m).Valid ((x.stage U).bill F m) (F.window F) 1 (.id _) :=
  (a.ready fun _ => id).valid a a.atMark

theorem anchor_pull {J : Type} (f : J → I) :
    (x.pull f).anchor (fun j => p (f j)) s F (fun j => m (f j)) =
      (x.anchor p s F m).retake f :=
  beacon_pull (F.daylot s) f

end Emission.Years

end OAI.NumberTheory.Langlands.LatticeModifications
