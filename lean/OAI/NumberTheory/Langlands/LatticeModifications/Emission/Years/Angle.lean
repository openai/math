module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pane
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Ascent
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Replay
public import OAI.NumberTheory.Langlands.LatticeModifications.SlideView

/-!
# Sliding a bare face abacus horizontally
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Emission.Years

open _root_.CategoryTheory PIT Supply Probe

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}

variable {σ : Type} [Finite σ] [Encodable σ]

/-- Companion to beacon at an enlarged station. -/
def mate (x : Years K T) (p : x.Buttons) (L : Daylot σ)
    (F : Face) (m n : T.Records) :
    Abacus (x.machine n) Idle (Line ℚ L.degree) :=
  ⟨(x.scenery.stamp m F).transfer (x.machine n).R,
    ((x.drum p m L F).shift n).ruler⟩

namespace Age

variable [Serre.Available.{0}] [Forge.DialLaw]
variable {x : Years K T} {p : x.Buttons} {s : ℕ → ℕ}
variable {m n : T.Records} {F G : Face}
variable {U : UFrame I} {d d' : Deck U} {r : ℝ}
variable (a : x.Age U p s d F m) (b : x.Age U p s d' G n)
    (h : Theme.Records.Augment U F m G n r)
include a b h

section
variable {L : Daylot σ} (l : L.Ok F s)
include l

theorem slider (k : ((x.stage U).bill F m).Setup) :
    Slider (M := x.machine m) (R := (x.machine n).R)
      ((x.stage U).bill F m) ((x.stage U).bill G n) (.id _)
      ((a.includes b h).seeds F.plainHead.eff)
      (x.beacon p L F m) (x.mate p L F m n) where
  toSkid := Playbill.skid (M := x.machine m) (R := (x.machine n).R)
    (C := (x.stage U).bill G n) (.id _) k (a.includes b h).slated (.id _) (fun _ => rfl)
  stamp := rfl
  reel := a.twin b h (a.drum_ready l)
  tag _ := rfl

theorem mate (k : ((x.stage U).bill F m).Setup) :
    (x.mate p L F m n).Valid ((x.stage U).bill G n) (L.stencil G) r⁻¹
      ((a.includes b h).seeds F.plainHead.eff) :=
  ⟨(a.slider b h l k).placed ((a.beacon l).loaded k)
    rfl (h.kit b.sound) (inv_pos.mpr h.pos) (h.scaled a b.sound),
    (a.shift b h (a.drum_ready l) (l.mono h.face)).calibrated b⟩

end

theorem tillLink {cap : ℕ} (k : ((x.stage U).bill F m).Stocked cap) :
    Nonempty (TillLink ((x.stage U).bill F m) ((x.stage U).bill G n)
      ((a.includes b h).seeds F.plainHead.eff) F.cone (F.route G) r) := by
  have l := Face.daylot_ok (A := F) (s := s) (fun _ => id)
  refine ⟨TillLink.pane a.anchor (a.mate b h l k.toSetup) k rfl ?_⟩
  have sl := (a.slider b h l k.toSetup).view (a.anchor.loaded k.toSetup)
    (x.viewer m) (F.plain_live G h.face h.slots)
  refine Eq.mp (congrArg _ (show 1 / r⁻¹ = r by simp)) ?_
  exact Roll.Faired.identical sl

end Age
end Emission.Years

end OAI.NumberTheory.Langlands.LatticeModifications
