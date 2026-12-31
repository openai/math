module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.World

/-!
# Activating a deck

At standard tags and an ordinary classical parameter we can play
the deck: send a frame, label and auxiliary vector to a valuation-ring
point by lifting the bare atlas point to the layer (the choice of
special point prescribed by the reading), then using proper modification.
We combine the parameters and the uniqueness condition into
`Activation` to make the tests convenient to use without geometric
prerequisites.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

open Langlands

open _root_.CategoryTheory Langlands.AG Shape

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {D : Setting R} {F : FieldOver R.toGround}
  (Y : Deck O σ) (r : Reading D O)

lemma spIncl_injective {A} : Function.Injective (Y.spIncl.app (A := A)) := by
  intro x y h
  refine Y.cart.app_ext h (Subtype.ext ?_)
  change O.spIncl.app _ = O.spIncl.app _
  rw [← Y.cart.w_app, ← Y.cart.w_app,h]

structure Arrived (t : unitBall F.K) (d : D.Stone) (p : Pilot S F) (w : F.Vec σ)
    (y : Y.space F.ring) : Prop where
  layer : r.Arrived t p d (Y.map.app y)
  vec (i) : core.proj R.p _ (Y.vec.app y i) = (w i : F.ring)

@[ext]
structure Activation (C : Scene S F) where
  t : unitBall F.K
  pos : 0 < -Real.log ‖t‖
  q : S.inputs F.ring
  hq : S.inputs.map F.red q = 0
  scene : C.At (Scene.qVal q)
  unique (d p w) : ∃! y, Y.Arrived r t d p w y

variable {Y r} {C : Scene S F}

namespace Arrived

variable {t : unitBall F.K} {d : D.Stone}
  {p : Pilot S F} {w : F.Vec σ} {y}

variable (h : Y.Arrived r t d p w y)

include h in
lemma specializes : ∃ x, Y.spIncl.app x = Y.space.map F.red y ∧
    Y.special.map.app x = r.pick p.badge.inspector d :=
  Y.cart.exists_app _ _ ((Y.map.naturality ..).trans h.layer.pick)

def root : RootPt Y.special R.home where
  badge := p.badge
  pt := h.specializes.choose
  low := by
    change _ = O.spBase.app (Y.special.map.app _)
    rw [h.specializes.choose_spec.2,r.base]; rfl

lemma red : Y.space.map F.red y = Y.spIncl.app h.root.pt := h.specializes.choose_spec.1.symm

lemma event : d ∈ h.root.event r := h.specializes.choose_spec.2.symm

end Arrived

namespace Activation

variable (A : Y.Activation r C) (d : D.Stone) (f : C.Framed) (w : F.Vec σ)

def pt := (A.unique d f.pilot w).exists.choose

lemma arrived : Y.Arrived r A.t d f.pilot w (A.pt d f w) :=
  (A.unique ..).exists.choose_spec

def root := (A.arrived d f w).root

lemma badge : (A.root d f w).badge = f.pilot.badge := rfl

lemma red : Y.space.map F.red (A.pt d f w) = Y.spIncl.app (A.root d f w).pt :=
  (A.arrived ..).red

lemma event : d ∈ (A.root d f w).event r := (A.arrived ..).event

lemma param : core.proj R.p _ (Y.t.app (A.pt d f w)) = (A.t : F.ring) :=
  (A.arrived ..).layer.param

lemma pt_smul (j : R.JAll) :
    A.pt d (j • f) w = A.pt (MulOpposite.op j • d) f w := by
  refine (A.unique ..).unique ?_ (A.arrived ..)
  have h := A.arrived d (j • f) w
  rw [Scene.Framed.pilot_smul] at h
  exact ⟨(r.arrived_smul_iff ..).mp h.layer,h.vec⟩

lemma root_smul (j : R.JAll) :
    A.root d (j • f) w = j • A.root (MulOpposite.op j • d) f w := by
  refine RootPt.ext ?_ (Y.spIncl_injective ?_)
  · change _ = j • (A.root _ f w).badge
    rw [badge, badge, Scene.Framed.pilot_smul]
    rfl
  · change _ = Y.spIncl.app (A.root _ f w).pt
    rw [← red, ← red, pt_smul]

end Activation

class PlayAPI (R : Roster) : Prop where
  unique {S : Shape R} {O : Layer S} {σ : Type} [Finite σ]
      {Y : Deck O σ} (hY : Y.Valid)
      {D : Setting R} {F : FieldOver R.toGround} (r : Reading D O)
      {t : unitBall F.K} (ht : 0 < -Real.log ‖t‖) (d p w) :
    ∃! y, Y.Arrived r t d p w y

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
