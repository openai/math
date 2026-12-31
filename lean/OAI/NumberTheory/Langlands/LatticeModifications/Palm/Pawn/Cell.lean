module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Flies
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Ration

/-!
# The extra row

For hinge arguments use one extra fee row before all the others.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open Supply Emission PIT XP Keel Lab DG Probe Teller _root_.Filter
open scoped Ac Topology

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

def yaw (j : ℕ) : ℕ → ℚ → ℚ
  | 0, y => y + 3 * P.ε j
  | d+1, y => stepFee (P.ε j) d y

lemma yaw_eq (j d y) : P.yaw j d y = y + (3-d : ℚ) * P.ε j := by
  cases d with
  | zero => simp [yaw]
  | succ d => rw [yaw, stepFee_eq]; push_cast; ring

namespace Fits

variable {P} (h : P.Fits b n)
include h

lemma yaw_late (d) {w y} (l : Live F P.a w y) (hy : 0 < y) :
    ∀ᶠ j in P.J.f, Live F P.A w (P.yaw j d y) := by
  have strict := hy.trans_le l.le
  have less : y < cap F P.A w :=
    l.le.trans_lt (mul_lt_mul_of_pos_right h.wider
      (pos_of_mul_pos_right strict h.pos.le))
  have lim : Tendsto (fun j => P.yaw j d y) P.J.f (𝓝 y) := by
    simpa only [mul_zero,add_zero,yaw_eq] using (h.limit.const_mul (3-d : ℚ)).const_add y
  exact (lim.eventually (Ioo_mem_nhds hy less)).mono fun _ he => ⟨l.white,he.1.le,he.2.le⟩

end Fits

variable [Serre.Available.{0}]

def pin (j d : ℕ) (v : P.scene.seed.Obj) : (P.row j).seeds.Obj :=
  (v.1,P.ρ j (P.yaw j d v.2))


namespace Spine

variable {P} (t : Spine P)

structure Cell where
  v : P.scene.seed.Obj
  u : Line ℚ t.d

namespace Cell

variable {t} (c : Cell t)

abbrev On := t.axle.live c.v c.u

/-- Flat xp receipt sheet. -/
abbrev sheet := t.cells.plate P.bill (P.quorum.obj c.v) c.u

/-- Row vertical sheet. -/
abbrev atRow (d j) := (t.cellsAt j).plate (P.row j) (P.pin j d c.v) c.u

abbrev lit (d j) := ((t.cellsAt j).roll (P.row j)).live (P.pin j d c.v) c.u

lemma lit_yard (h : P.Fits b n) (d j) :
    c.lit (d+1) j ↔ (t.vane h j).live (d,c.v) c.u := .rfl

abbrev box := c.sheet.box

abbrev w := c.sheet.tag.width

abbrev y := c.sheet.tag.yaw

lemma row_batch (d j) :
    (c.atRow d j).box = c.box.retake (Sigma.mk j) := rfl

lemma y_eq : c.y = c.v.2 + (t.ruler.tag c.u).yaw :=
  congrArg (· + _) (zero_add _)

lemma yaw (d j) : (c.atRow d j).tag.yaw = P.ρ j (P.yaw j d c.y) := by
  change 0 + P.ρ j (P.yaw j d c.v.2) + P.ρ j (t.ruler.tag c.u).yaw = _
  rw [zero_add, ← map_add, yaw_eq, yaw_eq, y_eq, add_right_comm]

variable {c} (k : c.On)
include k

lemma On.live : Live F P.a c.w c.y := k.1

lemma On.pos : 0 < c.y := by
  have l : Live F P.a c.w (0 + (c.v.2 - 1) + (t.ruler.tag c.u).yaw) := k.2
  rw [zero_add] at l
  rw [y_eq]
  linarith [l.nonneg]

lemma On.late (h : P.Fits b n) (d) : ∀ᶠ j in P.J.f, c.lit d j := by
  filter_upwards [h.yaw_late d k.live k.pos] with j l
  change (P.Q j).ledger.live c.w (c.atRow d j).tag.yaw
  rw [yaw]
  exact (h.aim j).live l

end Cell
end Spine

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
