module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LayoutData
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Archimedean estimates: listening to an LoopData

*Arithmetic estimates* H and §11.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open VolumeComparison Puiseux AnnularComparison Matrix CompositeHeights Equiv MarkedSystems Puiseux
open scoped Alphabet Matrix.Norms.L2Operator

variable [Digit] {V : Chapel} {I : Type} {i : I}
    {b : TestBlocks V} {a : Hour V I}
    {ι : Type}

structure Tent.Audible (t : Tent V) (e : ℕ+) (s w : ℂ) : Prop where
  small : ‖s‖ < t.rs
  nz : w ≠ 0
  low : ‖w‖ ^ e.val < t.rw

/-- The ideal full-rank matrices. -/
def Tent.matrices (t : Tent V) (b : TestBlocks V) : ArithmeticLayout.Blocks b.rank ℤ :=
  fun j => (t.g.L.chord (b.key j)).mat

namespace WindingLayout
variable (L : WindingLayout b a) (t : Tent V)

/-- β of the star markings. At g.c = q z. -/
def beta (p : a.Choice i) (s z : ℂ) : Perm L.X :=
  L.relabel p s z (fun j => a.star p t.g s (b.key j))

/-- Ideal in the arithmetic labeling (pair of sector permutations).
β = arithmetic to Betti. -/
def ideal (β : Perm L.X) (rev : Bool) : Perm (L.X × L.Y) :=
  let m := t.matrices b
  (L.joint β)⁻¹ * L.rack.sweep false (cond rev (-m) m) * L.joint β

def sharp (β : Perm L.X) (l : ι → ℕ) (v : ι) (d : ℕ) : Perm (L.label l v d) :=
  pageSector l (Fin d) (L.ideal t β) v

def turn (β : Perm L.X) (l : ι → ℕ) (v : ι) (d : ℕ) : Perm (L.label l v d) :=
  Rect.turn (rowMap l β v)

namespace LoopData

variable {L t} {e : ℕ+} (m : L.LoopData t e) (p : a.Choice i)

/-- Evaluation. Use with Listen. -/
def listen (s w : ℂ) (l : ι → ℕ) (v : ι) (d : ℕ) :
    GL (L.label l v d) ℂ :=
  Classical.epsilon fun g => g.val = evalM p.σ (fuse s w) (m.u l v d).val

structure Tone (s w : ℂ) (l : ι → ℕ) (v : ι) (d : ℕ) (c : ℝ) : Prop where
  abs : AbsoluteM p.σ (fuse s w) (m.u l v d).val
  abs_inv : AbsoluteM p.σ (fuse s w) (m.u l v d)⁻¹.val
  eval : evalM p.σ (fuse s w) (m.u l v d).val = (m.listen p s w l v d).val
  eval_inv : evalM p.σ (fuse s w) (m.u l v d)⁻¹.val = (m.listen p s w l v d)⁻¹.val
  det : (m.listen p s w l v d).val.det = 1
  cost : ‖(m.listen p s w l v d).val‖ ≤ Real.exp c
  inverse : ‖(m.listen p s w l v d)⁻¹.val‖ ≤ Real.exp c

structure IsCloseToPermutation (s w : ℂ) (β : Perm L.X) (l : ι → ℕ) (v : ι) (d : ℕ) (c : ℝ) : Prop where
  fast : ‖(m.listen p s w l v d).val - (L.sharp t β l v d).pmat ℂ‖ ≤ Real.exp c
  back : ‖(m.listen p s w l v d)⁻¹.val - ((L.sharp t β l v d)⁻¹).pmat ℂ‖ ≤ Real.exp c

/-- Uniform slope parameter N, arbitrary offset W. -/
structure Listen (N W : ℝ) : Prop where
  tone (s w : ℂ) (h : t.Audible e s w) {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) :
    m.Tone p s w l v d ((N * d + W) * (1 - Real.log (‖w‖ ^ e.val)))
  hol (s w : ℂ) (h : t.Audible e s w) {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) (x y) :
    DifferentiableAt ℂ (fun z : ℂ × ℂ => (m.listen p z.1 z.2 l v d).val x y) (s,w)
  approximatesPermutation (ha : a.Acts p t.g) (s z : ℂ) (hs : ‖s‖ < t.rs) (hw : q z = t.c)
      {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) :
    m.IsCloseToPermutation p s (q (z / e.val)) (L.beta t p s z) l v d (W - d / N)
  deck (s w w' : ℂ) (h : t.Audible e s w) (hw : w ^ e.val = w' ^ e.val) :
    ∃ n : ℤ, ∀ (cold : Perm L.C) {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ),
      let P := pm ℂ (L.turn (L.winding cold ^ n) l v d)
      m.listen p s w' l v d = P * m.listen p s w l v d * P⁻¹
  -- The static case is independent of the dummy variable.
  static (motion : V.sheet = none) (s w : ℂ) {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) :
    m.listen p s w l v d = m.listen p 0 w l v d

end LoopData
end WindingLayout
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
