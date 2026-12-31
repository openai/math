module

public import OAI.NumberTheory.Langlands.LatticeModifications.PaletteRename
public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Seam
import OAI.NumberTheory.Langlands.LatticeModifications.PaletteMore

/-!
# Connectedness for unary seams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter

variable {Leg I J : Type} {c : ClockData Leg} {u : UFrame I} {v : UFrame J}

namespace Ramp

variable {x y : Ramp c I} {x' y' : Ramp c J}
variable (W : (I → c.Color) → (J → c.Color) → Prop)

/-- Namewise compatibility (when shapes match). -/
def Weld (x : Ramp c I) (x' : Ramp c J) : Prop :=
  ∀ a ∈ x.shape, W (x.col a) (x'.col a)

variable {W}

theorem Weld.patch (h : Weld W x x') (k : Weld W y y') (e : x.shape = x'.shape) :
    Weld W (x.patch y) (x'.patch y') := by
  intro a ha
  rw [patch_col, patch_col, ← e]
  split
  · exact h _ ‹_›
  · exact k _ ((Finset.mem_union.mp ha).resolve_left ‹_›)

theorem Weld.rename (h : Weld W x x') (n) : Weld W (x.rename n) (x'.rename n) := by
  intro _ ha
  obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp ha
  rw [rename_col, rename_col]
  exact h _ ha'

end Ramp

namespace Travel.Seam

variable [Fintype Leg] {N N' : Type*}
variable {R : Realm u (Palette c u) N} {R' : Realm v (Palette c v) N'} {S : Seam R R'}

/-- Pairs match by namewise compatibility of their colors. -/
structure ByName (S : Seam R R') (slot : ℕ)
    (P : (I → c.Color) → Prop) (P' : (J → c.Color) → Prop)
    (W : (I → c.Color) → (J → c.Color) → Prop) : Prop where
  left {x} : R.pal x ↔ x.Pal slot P
  right {x'} : R'.pal x' ↔ x'.Pal slot P'
  weld {x x'} : S.weld x x' ↔ Ramp.Weld W x.toRamp x'.toRamp

namespace ByName

variable {slot : ℕ} {P : (I → c.Color) → Prop} {P' : (J → c.Color) → Prop}
variable {W : (I → c.Color) → (J → c.Color) → Prop} (h : S.ByName slot P P' W)
variable {x y : Palette c u} {x' y' : Palette c v}
include h

lemma patch (hx : S.Match x x') (hy : S.Match y y') :
    S.Match (x.patch y) (x'.patch y') :=
  ⟨h.left.mpr ((h.left.mp hx.left).patch (h.left.mp hy.left)),
    h.right.mpr ((h.right.mp hx.right).patch (h.right.mp hy.right)),
    congrArg₂ (· ∪ ·) hx.shape hy.shape,
    h.weld.mpr ((h.weld.mp hx.weld).patch (h.weld.mp hy.weld) hx.shape)⟩

lemma rename (hx : S.Match x x') (n) : S.Match (x.rename n) (x'.rename n) :=
  ⟨h.left.mpr ((h.left.mp hx.left).rename n),
    h.right.mpr ((h.right.mp hx.right).rename n),
    congrArg (Finset.map _) hx.shape,
    h.weld.mpr ((h.weld.mp hx.weld).rename n)⟩

lemma connected : S.Connected := by
  intro x x' y y' hx hy
  obtain ⟨n, hd⟩ := x.toRamp.rename_disjoint (shape x ∪ shape y)
  have ha := h.rename hx n
  change Disjoint (shape (x.rename n)) _ at hd
  have hd' : Disjoint (shape (x'.rename n)) (shape x' ∪ shape y') := by
    rwa [← ha.shape, ← hx.shape, ← hy.shape]
  rw [Finset.disjoint_union_right] at hd hd'
  exact ⟨_, _, _, _, _, _, ha, h.patch ha hx, h.patch ha hy,
    Ramp.le_patch_right hd.1, Ramp.le_patch_right hd'.1, Ramp.le_patch, Ramp.le_patch,
    Ramp.le_patch_right hd.2, Ramp.le_patch_right hd'.2, Ramp.le_patch, Ramp.le_patch⟩

end ByName

end Travel.Seam

end OAI.NumberTheory.Langlands.LatticeModifications
