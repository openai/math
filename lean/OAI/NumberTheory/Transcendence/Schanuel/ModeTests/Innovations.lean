module

public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Expressions
public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.RowAgreement
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Scan

/-! # Packet comparison of distances of innovations (§K5)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Window Filter Topology

/-- The innovations for a family of arrays. -/
abbrev innovation [Sound] {p : Plan} {f : SelectedScales p} {X : Rack}
    {P : ℕ → ℕ} {m : ℕ → ℕ → ℕ} [∀ n, NeZero (P n)] [∀ n b, NeZero (m n b)]
    (j : ∀ n, Fin (P n))
    (x : On f (Modes X (full P m))) :
    On f (Modes X m) :=
  fun i s => scan (W := f.env i s) (m := m (f.n i)) (X := X.post p (f.n i)) (j (f.n i))
    (x i s)

/-- Assembly specification. Given row-test matching, distances in a slot
for ribbon expressions asymptotically agree across packets. -/
class Law : Prop where
  compare {p : Plan} [Sound] [HasCellAction] (f : SelectedScales p) (w : Waist p)
      (X : Rack) (r : ℕ → ℝ)
      (P : ℕ → ℕ) (m : ℕ → ℕ → ℕ)
      [∀ n, NeZero (P n)] [∀ n b, NeZero (m n b)]
      (j : ∀ n, Fin (P n))
      (hf : Matched f) (hX : p.Sized X) (hr : ∀ n, 0 < r n)
      (hp : ∀ᶠ n in p.U, (P n : ℝ) ≤ 2 * p.h n ^ 3)
      (hm : p.Fits (fun n b => m n b))
      (x y : On f (Modes X (full P m)))
      (hx : ModeExpr f w X r (full P m) x)
      (hy : ModeExpr f w X r (full P m) y)
      (M : ℝ) (h : ∀ᶠ i in f.V, ∀ s, ShiftedLattice.Strip (x i s) (y i s) M)
      (s s' : p.P) :
    Tendsto (fun i =>
      dist (innovation j x i s) (innovation j y i s) -
      dist (innovation j x i s') (innovation j y i s')) f.V (𝓝 0)

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
