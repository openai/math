module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Ledger

/-!
# A unary canvassing plan

One vertex, many equally weighted chunks, rational scales throughout.
We use a single primitive vertex price in this case. API here fixes the
canvas (before the money scale is chosen). It does not make the geometric
weakness or marking checks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Insertion

structure Baste (I : Type) where
  n : ℕ
  c : Canvas (Fin (n + 1)) I Unit I
  /-- Perturbation safety scale in wallet units. -/
  κ : ℝ

namespace Baste

variable {X : Type*} {I : Type} [Fintype I] [LinearOrder I]
  (b : Baste I) (w : Bean X Unit I)

abbrev J := Fin (b.n + 1)

abbrev knot := Knot b.J I b.c.d

def y (u : ℝ) (x : X) : Unit → I → ℝ := fun _ i => w.x x () i / u

def grid (u : ℝ) (x : X) : Grid b.J I := b.c.grid 0 (y w u x)

structure Sound (spread : ℝ) : Prop where
  label (i) : b.c.label i = ((), i)
  dim : b.c.d = w.F.r
  κ_pos : 0 < b.κ
  σ_eq : b.c.σ = (Fintype.card b.J : ℝ)⁻¹
  small : b.c.Small
  upper (i) : b.c.T () i ≤ 1
  spread_le {i j} : i < j → spread * b.c.T () j ≤ b.c.T () i

abbrev Trial (P u : ℝ) : Prop :=
  w.Trial b.c.T b.c.ε P u

def Hit [Nonempty I] (u : ℝ) (x : X) : Prop :=
  b.c.Hit 0 (y w u x)

variable {b w} {u P spread : ℝ}

omit [Fintype I] [LinearOrder I] in
lemma between (w : Bean X Unit I) (hu : 0 < u) (x : X) :
    w.Between x u (y w u x) :=
  fun _ i => ⟨(), (), by simp [y, hu.ne']⟩

lemma Sound.test (h : b.Sound w spread) (hw : w.Law) (t : b.Trial w P u) (x : X) :
    b.c.Test w.F w.K (y w u x) (w.ready b.c.T P u x) where
  small := h.small
  dim := by simp [h.dim]
  forest := hw.test t (between w t.money x)

lemma hit [Nonempty I] {k : b.knot} {x : X}
    (hk : k.colors = (b.grid w u x).close b.c.τ) :
    b.Hit w u x := by
  have := k.chamber
  rw [hk] at this
  exact this

lemma Sound.cost (h : b.Sound w spread) (u : ℝ) (x : X) (j : b.J) (i : I) :
    (b.grid w u x).cost j i =
      b.c.σ * (w.x x () i / u - b.c.T () i) + b.c.δ * Shift.weight j i := by
  have := b.c.cost_label 0 (y w u x) j () i
  rw [show b.c.label.symm ((), i) = i by rw [← h.label, Equiv.symm_apply_apply],
    Pi.zero_apply, zero_add] at this
  exact this

end Baste
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
