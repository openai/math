module

public import OAI.NumberTheory.Langlands.GradingDefs
public import OAI.NumberTheory.Langlands.Shares
public import OAI.NumberTheory.Langlands.RankHom

/-!
# Plain and marker copies

Data to which we will apply Paper 7 `lem:copies`. Work in grade systems
such as BT windows or interval subquotients. `X` will be on the passive
register; `Y` will include the active one too, at an arithmetic slab.
Both are normalized to the same mass (usually 1).

`GradeSys.Hom` is a **plain** copy; with respect to this fixed copy
various marker layouts may be available.
`Patch` is a system of marker slots. We ask for preservation of **joins**
and a gap bound (not exact rank preservation in a slot, since the image
may undergo a further quotient). The join of decorations on all slots gives
the assembled marker copy. Once total rank loss is negligible, the assembly is
a rank hom in the limit.

We only ask that the slot of a layer is included in the layer of the slot.
This suffices for comparing the limiting rank hom with grading.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GradeSys

/-- Grade-system embedding. -/
structure Hom (X Y : GradeSys) where
  copy (w : PosReal) : RankHom (X.win w) (Y.win w)
  scale (w : PosReal) : (copy w).scale = 1
  layer_copy {w a v} (h : Fits w a v) (x : X.win w) :
    Y.layer a v (copy w x) = copy v (X.layer a v x)

variable {X Y : GradeSys}

/-- A family of slots. -/
structure Patch (H : Hom X Y) (B : Shares) where
  mark (g : B) (w : PosReal) : X.win w → Y.win w
  le_copy (g : B) (w : PosReal) (x : X.win w) : mark g w x ≤ H.copy w x
  mark_sup (g : B) (w : PosReal) (x y : X.win w) :
    mark g w (x ⊔ y) = mark g w x ⊔ mark g w y
  gap_le (g : B) (w : PosReal) (x y : X.win w) :
    gap (mark g w x) (mark g w y) ≤ B.wt g * gap x y
  le_layer_mark (g : B) {w a v} (h : Fits w a v) (x : X.win w) :
    mark g v (X.layer a v x) ≤ Y.layer a v (mark g w x)

variable {H : Hom X Y} {B : Shares}

/-- Assemble decorated markers on a window. -/
def Patch.assemble (P : Patch H B) (w : PosReal) (x : B.Power (X.win w)) : Y.win w :=
  ⨆ g : B, P.mark g w (x g).val

/-- Rank missed by the full assembly. -/
def Patch.miss (P : Patch H B) (w : PosReal) : ℝ :=
  Y.mass - rk (P.assemble w ⊤)

end OAI.NumberTheory.Langlands.GradeSys
