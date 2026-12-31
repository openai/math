module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Theater
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Choir

/-!
# One performance day
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open scoped Classical
open Chorale Filter
open scoped _root_.Topology

variable {Z : Finset ℕ} {ι : Type} [Fintype ι]

/-- Fix also venue scale, point, prices. `x` is the left base fee, `y` right.
One such day for a troupe bank. -/
structure Day (Z : Finset ℕ) (ι : Type) [Fintype ι] extends Festival Z ι where
  z : ℝ
  point : Z × ι → ℝ
  x : ℝ
  y : ℝ
  w : ℝ
  depth : 0 < z
  x0 : 0 ≤ x
  y0 : 0 ≤ y
  wp : 0 < w

namespace Day

variable (d : Day Z ι)

def center := d.z • d.point

def step := (d.z*d.w) • d.beat

def through := d.x + d.y + d.w

lemma through_pos : 0 < d.through :=
  add_pos_of_nonneg_of_pos (add_nonneg d.x0 d.y0) d.wp

def book := d.program d.through d.through_pos

def slack := d.spare d.through

lemma ceiling : d.slack.high = d.through + Z.card * d.book.P := rfl

lemma floor {s : Tint} (hs : 0 ≤ s) : Floor d.book d.slack.tint s where
  le a := (Repertoire.floor_nonpos d.Q).trans (hs a)
  low a r hr j := by
    change Repertoire.floor d.Q ≤ (Pi.single a r : Tint) j
    rw [Pi.single_apply]
    split
    · exact Repertoire.floor_le d.Q hr
    · exact Repertoire.floor_nonpos d.Q

structure Turn where
  packet : Pkt Z ι
  timing : Timing packet d.α d.c d.Q.ε d.beat
  b : ℝ
  b0 : 0 ≤ b
  le : b ≤ d.x + d.y

def left : d.Turn :=
  ⟨_, d.lead, d.x, d.x0, le_add_of_nonneg_right d.y0⟩

def right : d.Turn :=
  ⟨_, d.follow, d.y, d.y0, le_add_of_nonneg_left d.x0⟩

namespace Turn

variable {d} (t : d.Turn)

def top := t.b + d.w
def base (a : ℝ) := t.b + d.w * a
def lag (k : Z) := d.w * (t.timing.L * d.beat k)
def slide := d.through - t.top
def ratio (g : ℝ) := d.z⁻¹ * (d.α * t.packet.a / g)

lemma ratio_pos {g} (hg : 0 < g) : 0 < t.ratio g :=
  mul_pos (inv_pos.mpr d.depth) (div_pos (mul_pos d.ap t.packet.pos) hg)

lemma top_le : t.top ≤ d.through :=
  add_le_add_left t.le _

lemma lag_pos (k) : 0 < t.lag k :=
  mul_pos d.wp (mul_pos t.timing.l_pos (t.timing.beat_pos k))

lemma base_nonneg {a} (ha : 0 ≤ a) : 0 ≤ t.base a :=
  add_nonneg t.b0 (mul_nonneg d.wp.le ha)

lemma base_mono : Monotone t.base :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h d.wp.le) _

lemma base_add (a x) : t.base (a+x) = t.base a + d.w * x := by
  unfold base; ring

lemma fits {a x} (ha : a ≤ 1-d.Q.ε) (hx : x ≤ d.Q.ε) :
    t.base (a+x) ≤ t.top := by
  simpa [base, top] using t.base_mono (show a+x ≤ 1 by linarith)

lemma fits_lag {a} (ha : a ≤ 1-d.Q.ε) (k) :
    t.base a + t.lag k ≤ t.top := by
  rw [lag, ← base_add]
  exact t.fits ha (t.timing.ends k)

end Turn

lemma slide_left : d.left.slide = d.y := by
  unfold Turn.slide through Turn.top; dsimp [left]; ring

lemma slide_right : d.right.slide = d.x := by
  unfold Turn.slide through Turn.top; dsimp [right]; ring

end Day

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
