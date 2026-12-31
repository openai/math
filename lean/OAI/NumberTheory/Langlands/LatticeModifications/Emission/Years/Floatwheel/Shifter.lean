module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Ascent
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slider

/-!
# Shifting any bare wheel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Emission.Years.Floatwheel
open _root_.CategoryTheory Supply PIT Probe

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {x : Years K T} {p : x.Buttons} {m : T.Records}
variable {σ : Type} [Finite σ] {L : Daylot σ}

def base (z : x.Floatwheel p m L) (F : Face) : Abacus (x.machine m) Idle (Line ℚ L.degree) :=
  ⟨x.scenery.stamp m F, z.ruler⟩

def copy (z : x.Floatwheel p m L) (F : Face) (n : T.Records) :
    Abacus (x.machine n) Idle (Line ℚ L.degree) :=
  ⟨(x.scenery.stamp m F).transfer (x.machine n).R,(z.shift n).ruler⟩

variable [Serre.Available.{0}] [Forge.DialLaw]
variable {s : ℕ → ℕ} {n : T.Records} {F G : Face}
variable {U : UFrame I} {d d' : Deck U} {r : ℝ}
variable {z : x.Floatwheel p m L}
variable (v : z.Ready U F) (a : x.Age U p s d F m)
include v a

theorem Ready.base_valid :
    (z.base F).Valid ((x.stage U).bill F m) (L.stencil F) 1 (.id _) :=
  v.valid a a.atMark

variable (b : x.Age U p s d' G n)
    (h : Theme.Records.Augment U F m G n r)
    (k : ((x.stage U).bill F m).Setup)
include b h k

theorem Ready.slider :
    Slider (M := x.machine m) (R := (x.machine n).R)
      ((x.stage U).bill F m) ((x.stage U).bill G n) (.id _)
      ((a.includes b h).seeds F.plainHead.eff)
      (z.base F) (z.copy F n) where
  toSkid := Playbill.skid (M := x.machine m) (R := (x.machine n).R)
    (C := (x.stage U).bill G n) (.id _) k (a.includes b h).slated (.id _) (fun _ => rfl)
  stamp := rfl
  reel := a.twin b h v
  tag _ := rfl

theorem Ready.copy_valid (inc : L.Ok G s) :
    (z.copy F n).Valid ((x.stage U).bill G n) (L.stencil G) r⁻¹
      ((a.includes b h).seeds F.plainHead.eff) :=
  ⟨(v.slider a b h k).placed ((v.base_valid a).loaded k)
    rfl (h.kit b.sound) (inv_pos.mpr h.pos) (h.scaled a b.sound),
    (a.shift b h v inc).calibrated b⟩

end Emission.Years.Floatwheel

end OAI.NumberTheory.Langlands.LatticeModifications
