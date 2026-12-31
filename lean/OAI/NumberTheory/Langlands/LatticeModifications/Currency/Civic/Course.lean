module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Avenue
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.GridAPI

/-!
# Width controls for sparse payment requests

Fix an interior width direction v. For paid requests we use direction
(v, 1). The paid starts in `Launch` are the ones of interest for Civic.

Ease for propagation:
* The less direct request ("hop") allows a rectangular pencil choice:
  even d hop steps *backwards* from the reference point, one can make
  this start.
* Also ensure the payment ray extends backwards past yaw zero without
  leaving the prescribed width range.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic

open Supply PIT Cuisine Tide

set_option autoImplicit false

/-! ## Taking steps on the mesh

Width parameters for sparse appointment. Control even when
the grid doesn't itself use a mesh-friendly step.
-/

section
open Pair

structure Mesh where
  points : AddSubgroup ℚ
  dense : Dense (points : Set ℚ)

structure Stride (m : Mesh) (d : ℕ) where
  plate : Pair.Plate d 0
  b : ℚ
  pos : 0 < b
  mesh : plate.step * b ∈ m.points

namespace Stride

variable {m : Mesh} {d : ℕ} (s : Stride m d)

/-- Tile parameter when the stencil moves in Direction by `s.b`. -/
abbrev atTile (i : s.plate.Point) := s.plate.grade i * s.b

def span : ℚ := (s.plate.step * s.b) * (s.plate.top + 1)

lemma loc (i : s.plate.Point) :
    s.atTile i ∈ m.points ∧ s.atTile i ∈ Set.Ico 0 s.span := by
  refine ⟨?_, mul_nonneg (s.plate.grade_nonneg _) s.pos.le, ?_⟩
  · rw [atTile, s.plate.grade_eq, mul_comm s.plate.step, mul_assoc, ← zsmul_eq_mul]
    exact zsmul_mem s.mesh _
  · rw [atTile, s.plate.grade_eq, mul_right_comm]
    apply mul_lt_mul_of_pos_left _ (mul_pos s.plate.pos s.pos)
    have : (i.val () : ℚ) ≤ s.plate.top := by exact_mod_cast (i.property ()).2
    exact this.trans_lt (lt_add_one _)

/-- Scale up by a positive integer. -/
abbrev scale (n : ℕ) (pos : 0 < n) : Stride m d where
  plate := s.plate
  b := n * s.b
  pos := mul_pos (by positivity) s.pos
  mesh := by
    rw [mul_left_comm, ← nsmul_eq_mul]
    exact nsmul_mem s.mesh _

theorem tiny [GridAPI] (m : Mesh) (d : ℕ) {ε : ℚ} (pos : 0 < ε) :
    ∃ s : Stride m d, s.plate.Ready (Pair.Plate.height d) ∧ s.span < ε := by
  obtain ⟨p, hp⟩ := (Pair.Plate.here d).get
  have top : 0 < (p.top : ℚ) + 1 := by positivity
  obtain ⟨t, mem, p0, p1⟩ := m.dense.exists_between (div_pos pos top)
  have c : p.step * (t / p.step) = t := mul_div_cancel₀ t p.pos.ne'
  let s : Stride m d := ⟨p, _, div_pos p0 p.pos, c.symm ▸ mem⟩
  exact ⟨s, hp, by simpa only [span, s, c] using (lt_div_iff₀ top).mp p1⟩

end Stride

end

section

structure Interior (F : Face) (v : Qty) : Prop where
  support : F.supports v
  pos : ∀ i ∈ F, 0 < v i

variable {F : Face}

lemma Interior.smul {v} (h : Interior F v) {b : ℚ} (p : 0 < b) : Interior F (b • v) :=
  ⟨fun i hi => by simp [h.support i hi], fun i hi => mul_pos p (h.pos i hi)⟩

lemma Interior.white {v} (h : Interior F v) : F.White v where
  supports := h.support
  nonneg i := by
    by_cases e : i ∈ F
    · exact (h.pos _ e).le
    · exact (h.support i e).ge
  positive r hr := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨_, h.pos _ hc⟩

structure Course (p : Bay F) (a : ℚ) where
  m : Mesh
  v : Qty
  interior : Interior F v
  steep : 1 < XP.cap F a v
  w : Qty
  room : ∃ e : ℚ, 0 < e ∧ p.Wide (w - e • v)
  hops : Set (F → ℚ)
  dense : Dense hops
  ε : ℚ
  pos : 0 < ε

variable {p : Bay F} {a : ℚ}
variable (c : Course p a)

structure Clears (x : Qty) (y : ℚ) : Prop where
  aim : Aim p.Wide p a x y
  past : ∃ e : ℚ, 0 < e ∧ p.Wide (x - (y+e) • c.v)

lemma Clears.canyon {c : Course p a} {x y} (h : Clears c x y)
    {b : ℚ} (pos : 0 < b) :
    ∃ q ≥ (0 : ℚ), y = q*b ∧ ∃ e > (0 : ℚ), F.White (x - (q+e) • (b • c.v)) := by
  obtain ⟨e, he, we⟩ := h.past
  exact ⟨_, div_nonneg h.aim.nonneg pos.le, (div_mul_cancel₀ y pos.ne').symm,
    _, div_pos he pos, by rw [smul_smul, ← add_div, div_mul_cancel₀ _ pos.ne']; exact we.1⟩

structure Launch (d : ℕ) where
  x : Qty
  y : ℚ
  ok : Clears c x y
  route : (y = 0 ∧ ∃ t ∈ c.m.points, t ∈ Set.Ico 0 c.ε ∧ x = c.w + t • c.v) ∨
    (y ∈ c.m.points ∧ y ∈ Set.Ioo 0 c.ε ∧ Clears c c.w y ∧
     ∃ h : Qty, x = c.w + h ∧ Interior F h ∧ (∀ i ∈ F, h i < c.ε) ∧
        (fun i : F => h i) ∈ c.hops ∧ Clears c (c.w - (d : ℚ) • h) y)

lemma Interior.raise {x : Qty} (s : p.Sound) (wx : p.Wide x) {v} (h : Interior F v) :
    p.Wide (x + v) :=
  bay_add s wx h.support h.white.nonneg

namespace Course

lemma wide (s : p.Sound) : p.Wide c.w := by
  obtain ⟨e, pos, we⟩ := c.room
  simpa using (c.interior.smul pos).raise s we

lemma live {b : ℚ} (pos : 0 < b) : XP.Live F a (b • c.v) b := by
  refine ⟨(c.interior.smul pos).white, pos.le, ?_⟩
  have := mul_le_mul_of_nonneg_left c.steep.le pos.le
  simpa [XP.cap, ← Finset.mul_sum, mul_left_comm a b] using this

lemma aim (s : p.Sound) (ha : 0 < a) : Aim p.Wide p a c.w 0 :=
  let h := c.wide s
  .free h s ha h.1.nonneg h.2

end Course

end

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Civic
