module

public import OAI.Yamabe.Surgery.Klein.BasicDefinitions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace OAI

/-!
# Doubling the Klein hexagon: definitions

`Pants` models an open pair of pants with three marked closed cuffs.
It has a compact core bounded by the cuffs, plus short open collars
beyond the cuffs. This slight extension permits working throughout with
manifolds without boundary. Concretely it consists of two copies of
`Klein.half` glued along their boundary (the three negative edges);
here `half` already extends across the positive edges. Likewise the
compact core consists of two copies of `Klein.hex`.

To implement the double and get its topology economically, use a pair
of graphs over `half` coinciding precisely on the negative edges. The
graphs do *not* define the smooth structure. That will use two charts:
"panels" extending the two sides across their negative edges by
hyperbolic reflection.
-/

public section
noncomputable section

namespace Yamabe.Surgery
open Klein

local notation "B" => ℝ × ℝ

/-- Fold height distinguishing sides of the double. -/
@[expose] def Pants.height (b : Bool) (x : B) : ℝ :=
  (if b then -1 else 1) * ∏ i : Fin 3, (q i x + 1)

/-- Open extension of a compact pair of pants. -/
structure Pants where
  /-- Projection onto the model half. -/
  coordinate : B
  coordinate_mem : coordinate ∈ half
  foldHeight : ℝ
  foldHeight_mem : ∃ b, foldHeight = Pants.height b coordinate

namespace Pants

/-- Front (`false`) or rear (`true`) closed half. -/
@[expose] def side (b : Bool) : Set Pants := {a | a.foldHeight = height b a.coordinate}

/-- Negative edge (doubling seam) with label i. -/
@[expose] def edge (i : Fin 3) : Set Pants := {a | q i a.coordinate = -1}

/-- Compact pair of pants. -/
@[expose] def core : Set Pants := {a | a.coordinate ∈ hex}

/-- Extended chart domain: allow overrun along any negative edge. -/
@[expose] def W : Set B := {x | x ∈ collaredHexagon ∧ ∀ i, -width < (toSeam i x).1}

@[expose] def inSpace (a : Pants) : B × ℝ := (a.coordinate, a.foldHeight)

instance : TopologicalSpace Pants := .induced inSpace inferInstance

instance : MeasurableSpace Pants := borel Pants

instance : BorelSpace Pants := ⟨rfl⟩

theorem half0 : (0 : B) ∈ half := by
  have hc : 0 < C := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (by positivity))
  have hq (i : Fin 3) : q i 0 = 0 := by simp [q]
  refine ⟨⟨?_, fun i => ?_⟩, fun i => ?_⟩
  · show dot 0 0 < 1
    simp [dot]
  · simpa [toCuff, S, T, dot, hq] using (show -width < C from lt_trans (by norm_num [width]) hc)
  · simp [hq]

instance : Inhabited Pants :=
  ⟨⟨0, half0, height false 0, false, rfl⟩⟩

open Classical in
@[expose] def basic (b : Bool) (x : B) : Pants :=
  if hx : x ∈ half then ⟨x, hx, height b x, b, rfl⟩ else default

-- Reflection index for points outside half.
@[expose] def overEdge (x : B) : Fin 3 :=
  Classical.epsilon fun i => q i x < -1

open Classical in
/-- Panel chart on W. Direct projection on half; reflected projection to the
other side beyond a negative edge. -/
def panel (b : Bool) (x : B) : Pants :=
  if x ∈ half then basic b x else basic (!b) (reflect (overEdge x) x)

open Classical in
theorem panel_def (b : Bool) (x : B) :
    panel b x =
    if x ∈ half then basic b x else basic (!b) (reflect (overEdge x) x) := by rfl

/-- Panel permutation symmetry. If `f`, also exchange sides.
Here σ acts on edge labels by i ↦ σ i. -/
def symm (σ : Equiv.Perm (Fin 3)) (f : Bool) (a : Pants) : Pants :=
  panel (xor f (Classical.choose a.foldHeight_mem)) (Klein.sym σ a.coordinate)

theorem symm_def (σ : Equiv.Perm (Fin 3)) (f : Bool) (a : Pants) :
    symm σ f a = panel (xor f (Classical.choose a.foldHeight_mem)) (Klein.sym σ a.coordinate) := by rfl

end Pants
end Yamabe.Surgery

end

end

end OAI
