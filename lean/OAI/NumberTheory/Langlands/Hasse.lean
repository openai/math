module

public import OAI.NumberTheory.Langlands.AG.GD.Pixel
public import OAI.NumberTheory.Langlands.AG.Cup.Stroke
public import OAI.NumberTheory.Langlands.AG.DimensionRelative

/-!
# Successive cuts

We work in depth units such that the allowed line cost is `q * L`,
where `L` is itself the line for the cut equations. A common exponent
`e` corresponds to `q = 1/e` and the cut line here including the exponent.

Raw syntax for systems. For `i = 0,...,r`, we have a section to cut
from step `i` to step `i+1`, defined on step `i`.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.GD.Pixel
open Space

variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {s t u : Pixel G}

def narrow (h : t ≤ s) : t.space ⟶ s.space :=
  s.lift t.reduced fun p => le_iff.mp h (t.mem p)

def down (h : t ≤ s) : Map t.gd s.gd (narrow h) :=
  s.liftMap t.reduced t.map _

@[simp] lemma narrow_rfl (s : Pixel G) : narrow (s := s) le_rfl = 𝟙 _ := rfl

@[simp] lemma down_rfl (s : Pixel G) : down (s := s) le_rfl = refl _ := rfl

@[simp] lemma narrow_trans (g : u ≤ t) (h : t ≤ s) :
    narrow g ≫ narrow h = narrow (g.trans h) := rfl

@[simp] lemma down_trans (g : u ≤ t) (h : t ≤ s) :
    (down g).trans (down h) = down (g.trans h) := rfl

end OAI.NumberTheory.Langlands.AG.GD.Pixel

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space GD

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

structure Hasse (s : G.Pixel) (r : ℕ) where
  q : ℝ
  L : ELine s.gd
  step : ℕ → G.Pixel
  sub (i) : step i ≤ s
  sec (i : Fin (r + 1)) : (L.pull (Pixel.down (sub i))).sheaf.val.Sec
  invariant (i : Fin (r + 1)) : (L.pull (Pixel.down (sub i))).sheaf.InvariantSec (sec i)

namespace Hasse
variable {s : G.Pixel} {r : ℕ} (H : Hasse s r)

def line : s.gd.lineR := H.q • RealCoeff.of H.L.cls

def cut (i : Fin (r + 1)) : Cup.Stroke (H.step i).gd :=
  ⟨_, H.sec i, H.invariant i⟩

lemma cut_line (i : Fin (r + 1)) :
    H.q • (H.cut i).cl = linePull (Pixel.down (H.sub i)) H.line := by
  rw [line,map_smul]
  exact congrArg (H.q • ·) (linePull_tmul (Pixel.down (H.sub i)) 1 H.L.cls).symm

/-- Expected dimension at stage i: overhead n plus r − i. -/
structure Proper (n : ℤ) : Prop where
  pos : 0 < H.q
  start : H.step 0 = s
  anti : Antitone H.step
  zero (i : Fin (r + 1)) :
    ptMap (H.step i).inc ⁻¹' (H.step (i.val + 1)).set = (H.sec i).zeroSet
  dim (i : Fin (r + 1)) : DimLE (H.step i).space (n + r - i.val)
  last : H.step (r + 1) = ⊥

end Hasse

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
