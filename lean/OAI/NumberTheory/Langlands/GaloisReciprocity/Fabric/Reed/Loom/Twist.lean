module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Coat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Weave
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Stroke.StrokeMap

/-!
# Gate symmetry of markings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

def twist (c : Backdrop T) (A : T.Atlas) [Loft A] (b : MountOp S B.R)
    (w : ℝ) (g : i.Gate j) :
    Skin c A b i w ≃o Skin c A b j w :=
  ((tLeft ((c.seat A).t.T w).gen).iso (B.R.nGen.iso (b.name g))).sub.dual

open OrderDual in
omit [House T] [c.Valid] [Braced b] in
theorem twist_eq (w : ℝ) (g : i.Gate j) (u : Skin c A b i w) :
    twist c A b w g u =
      toDual (b.r.weave ((c.seat A).t.T w) g.port u.ofDual) := by
  rw [b.r.weave_gate]
  rfl

variable {w : NNReal} {p : (duo T).pred (A.tapeWire w ⊗ₒ b.spark i)}
  {u : Skin c A b i w}

variable {L s} in
theorem Marked.twist_marked (h : L.Marked s w p u) (g : i.Gate j) :
    L.Marked s w ((duo T).map (A.tapeWire w ◁ₐ (b.name g).hom) p) (twist c A b w g u) :=
  h.iso (b.name g)

variable (w)

theorem coat_gate (g : i.Gate j) (d : Spot c b i) :
    L.coat s w ((field c b).push g.port d) = twist c A b w g (L.coat s w d) := by
  apply ((L.coat_marked s w _).eq ((L.coat_marked s w d).twist_marked g)).mpr
  rw [raw_push,b.coach_gate,(duo T).map_hom]
  exact ((A.gammaLaws _ _).pre _ _).trans
    ((duo T).map_hom ((tLeft _).iso (b.name g)) _).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
