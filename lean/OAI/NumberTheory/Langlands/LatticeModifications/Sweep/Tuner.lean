module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Listen
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Piano
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# One-axis testimony
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

/-- A station's glance through the full tester,
and its reference stencil. -/
structure Tuner (X : Dial) {ι : Type} (U : Test ι) (C : DGCat.{0}) where
  σ : Lab.Stencil Unit ι
  glance : X.C ⟶ U.Rep C

namespace Tuner

variable {X : Dial} {ι : Type} {U : Test ι} {C : DGCat.{0}}
variable (t : Tuner X U C)

abbrev Rod (d : ℕ) := U.Pencil (one d) t.σ

/-- A packet at the indicated station label. -/
def Tuned (a : U.Packet) (x : ℚ) : Prop :=
  U.rank a = 1 ∧ U.label a = t.σ.label (pt x)

variable {d : ℕ}
abbrev wave (p : t.Rod d) (x : ℚ) : U.Packet :=
  p.f.obj (bundle (one d) (pt x))

lemma tuned (p : t.Rod d) (x) : t.Tuned (t.wave p x) x :=
  ⟨p.rank _,p.label _⟩

variable [Stable C]

structure Reads (d : ℕ) (D : Drum C) : Prop where
  rod : Nonempty (t.Rod d)
  rich : ∃ b, U.Rich b
  interior (z : ℍ) : t.σ.route (here z) ∈ U.cone.tube
  prices : ∃ h, ∀ z, (X.price z).Display ((U.venue D.P h).P.price
    (t.σ.route (here z))) t.glance.h

variable [RoofLaw]

def sonar (D : Drum C) (p : t.Rod d) : Sonar d X where
  C := C
  base := D
  see := t.glance ≫ (p.arm.pre C).arr


abbrev play (a : U.Packet) : X.C ⟶ C :=
  t.glance ≫ (U.atPacket C a).arr

omit [Stable C] in
lemma wave_vert (p : t.Rod d) (x : ℚ) :
    (vert C (Probe.corner (one d) (pt x))).comp (p.arm.pre C) =
      U.atPacket C (t.wave p x) := by
  have := congrArg (fun a => vert C (K := U.T.bar) a) (p.arm_ob (pt x))
  refine Eq.trans ?_ this
  exact p.arm.barMap.vert_pull C _

lemma hear (p : t.Rod d) (x : ℚ) (D : Drum C) :
    (t.sonar D p).hear x = t.play (t.wave p x) := by
  change (t.glance ≫ (p.arm.pre C).arr) ≫ (vert C _).arr = _
  rw [Category.assoc, ← Strict.arr_comp,wave_vert]


variable [PricingAPI] [Test.PianoLaw]

lemma Reads.truePrice {D : Drum C} (h : t.Reads d D) (p : t.Rod d) :
    (t.sonar D p).TruePrice := by
  obtain ⟨_,r⟩ := h.rich
  obtain ⟨g,k⟩ := h.prices
  intro z
  have P := p.display r ⟨D.P,D.full⟩ (fun _ => z.im_pos) (h.interior z) (h := g)
  exact ((k z).trans (P.of_iso (p.arm.pre C).hArr.symm)).of_iso (DMap.hComp ..).symm

end Tuner
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
