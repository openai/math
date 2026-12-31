module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Taut
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Relay
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pipe
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.Display

/-! # Post a sonar on another drum -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane Probe

variable {d : ℕ} {X Y : Dial}
  {D : DGCat.{0}} [Stable D]

namespace Sonar

def relay (s : Sonar d X) (A : Drum D) (f : s.C ⟶ D) : Sonar d X where
  C := D
  base := A
  see := s.see ≫ pipe d f

lemma hear_relay (s : Sonar d X) (A : Drum D) (f : s.C ⟶ D) (u : ℚ) :
    (s.relay A f).hear u = s.hear u ≫ f := by
  change (s.see ≫ f.diag _) ≫ (vert D _).arr = (s.see ≫ _) ≫ f
  rw [Category.assoc, DMap.diag_vert, ← Category.assoc]

variable [PricingAPI] [ComparisonAPI]

lemma TruePrice.relay {s : Sonar d X} (p : s.TruePrice)
    {A : Drum D} {f : s.C ⟶ D} (e : s.base.P.Display A.P f.h) :
    (s.relay A f).TruePrice := fun z =>
  ((p z).trans (display_pipe e d z)).of_iso (DMap.hComp _ _).symm

end Sonar

private lemma sail {B C E : TriCat.{0}} {P : Price B} {Q : Price C} {R : Price E}
    {F : C ⥤ E} (e : Q.Display R F) {r a : ℝ} {v : B} {y : C} {z : E}
    (i : z ≅ F.obj y) (k : Drift P Q r a v y) :
    Drift P R r a v z where
  lower h _ t := R.high_iso (e.high (k.lower h t)) i.symm
  upper h := R.low_iso (e.low (k.upper h)) i.symm
  mass := by rw [R.mass_iso i, e.mass]; exact k.mass
  charge := by rw [R.Z_iso i, e.charge]; exact k.charge

variable [PricingAPI] [ComparisonAPI]

set_option backward.isDefEq.respectTransparency.types false in
lemma Cable.Taut.relay {c : Cable d X Y} {s : Sonar d Y} {r : Rigging} {home} {ξ}
    (h : c.Taut s r home ξ) {A : Drum D} {f : s.C ⟶ D}
    (e : s.base.P.Display A.P f.h) :
    c.Taut (s.relay A f) r home ξ := by
  let g := pipe d f
  have seen (z) : (s.base.sound d z).Display (A.sound d z) g.h := display_pipe e d z
  let i (u) : ((s.relay A f).listen u).h ≅ (s.listen u).h ⋙ g.h := by
    rw [Sonar.listen, Sonar.hear_relay]
    exact pipeComp d (s.hear u) f
  refine ⟨⟨h.pos, h.ty, h.motion, ?_, ?_, ?_⟩, h.steady, h.promise⟩
  · exact fun u k v => sail (seen I) ((i u).app _) (h.static u k v)
  · intro u hu v q hv a ha
    exact (A.sound d I).high_iso ((seen I).high (h.source u hu v q hv ha)) ((i u).symm.app _)
  · intro v z t
    exact ((miss_square (A.sound d z) t ((i c.y).hom.naturality (c.β v))).symm.trans
      (miss_display (seen z) t _)).trans (h.alpha v z t)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
