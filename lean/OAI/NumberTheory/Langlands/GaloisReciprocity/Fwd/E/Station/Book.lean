module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Cross
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Station.Ledger
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Ask
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MeshMore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Upright
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gas

/-! One-station account and prices. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

namespace Station

variable (e : Station P)

/-- Cold hidden direction (all wires together). -/
def dark {A} (p : Port e.hidden A) :=
  e.c.tag p (-temp e.W)

/-- Requested low pivot. -/
def test {A} (p : Port e.hidden A) :=
  pivot e.c p .low ∘ e.row .low

namespace State

variable {e} (y : e.State)

/-- Charge. -/
def q := charge e.c y.p e.g.F.board y.y

/-- Low price for cooled receiver. -/
def lo (L) (j) (s) := y.term .low .low (e.cooled j s) L

/-- High price. -/
def hi (B) (a) := y.term .high .high (e.scalar 0 (-a)) B

/-- Pulse with a high row. -/
def pulse (a : ℝ) : Pulse e.g y.A e.wire where
  fresh := e.showGas (e.scalar 0 (-a))
  gate w := tug y.p (e.row .high w)
  fraction := 1
  v₁ := e.c.tag (.right _ _) (-e.cycle * temp e.W)
  v₂ := e.c.tag (.right _ _) (e.cycle * temp e.W)
  v₃ := e.c.tag (keeps y.p) (P.Δ a * temp e.W)

@[instance_reducible]
def next (z : e.g.F.board.Flag (y.A.prod e.wire)) : e.State :=
  ⟨_, keeps y.p, z⟩

end State

/-- Iteration invariant through step n, with activation-radius increment B. -/
structure Book (B : ℝ) (n : ℕ) (y : e.State) : Prop where
  ledger : e.Ledger n y.q (dist y.y 0)
  active : e.Activated e.g ((n+1)*B) y.y
  low {L} : e.Low L → ∀ j, j = 1 ∨ j = 2 → ∀ s : ℝ, 0 ≤ s → s + n ≤ e.H ^ 21 →
    y.lo L j s ≤ e.reserve s

namespace Fit

variable {e} (h : e.Fit)
include h

lemma box_upright (d B) :
    (e.g.F.reduce (e.g.box d B)).Upright :=
  h.sound.upright_reduce (box_mass_pos ..)

lemma box_rank (d B) : (e.g.F.slot (e.g.box d B)).rank = 1 :=
  (h.box_upright d B).rank.trans h.sound.board_rank

lemma scene_sound (X) : (e.g.scene X).Sound :=
  e.g.scene_sound h.sound.toSlotLaw X

lemma lo_eq (y : e.State) (L j s) :
    y.lo L j s =
      (e.g.low y.y L).cost (e.showGas (e.cooled j s)) (e.test y.p) +
        plain e.W e.c .low (e.cooled j s) := by
  change _ + (e.g.F.slot _).rank * _ = _
  rw [h.box_rank, one_mul]
  rfl

end Fit

lemma warm_cooled (j s d) :
    EN.warm (e.cooled j (s+d)) d = e.cooled j s := by
  rw [cooled, EN.warm_warm, show -(s+d)+d = -s by ring]
  rfl

namespace Healthy

variable {e} (h : e.Healthy) {A : Alphabet}
include h

lemma sqrt_dim : √(P.d : ℝ) ≤ e.H :=
  (Real.sqrt_le_iff).mpr ⟨h.pos.le, h.dim_le.trans (by simpa using h.mono (by decide : 1 ≤ 2))⟩

lemma dark_le (p : Port e.hidden A) : dist (e.dark p) 0 ≤ e.H := by
  have := h.nt
  have g := tag_group_norm p h.valid (-1)
  rw [neg_one_mul, abs_neg, abs_one, one_mul] at g
  exact g.le.trans h.sqrt_dim

lemma q_le (y : e.State) : |y.q| ≤ dist y.y 0 * e.H := by
  change |Score.pair _ (e.g.F.board.play (e.dark y.p)).toScore| ≤ _
  rw [← Score2.pairing_eq]
  refine (abs_pairing_le ..).trans (mul_le_mul_of_nonneg_left ?_ dist_nonneg)
  rw [← Screen.play_zero, Screen.dist_play, h.sound.board_rank, one_mul]
  exact h.dark_le _

lemma plain_step (j s d) :
    plain e.W e.c .low (e.cooled j s)
      = plain e.W e.c .low (e.cooled j (s+d)) + d := by
  have := h.nt
  exact (congrArg _ (e.warm_cooled j s d).symm).trans (h.valid.plain_low_warm ..)

lemma dial_low (y : e.State) (L) {j} (hj : j ≤ 3) {t} (ht : |t| ≤ e.M ^ 87) :
    y.term .low .low (e.scalar j t) L ≤ y.lo L j t + 2 * (Noise.loss e.k * |t|) := by
  have := h.nt
  rw [add_comm, ← sub_le_iff_le_add]
  refine ((abs_le.mp (abs_ask_sub_le y.p .low h.valid (h.scene_sound _)
    _ _ _ _ _)).2).trans ?_
  rw [dist_self, zero_add, dist_comm]
  gcongr
  exact h.dial_error hj ht

variable [PriceAPI]

/-- Low (pre-plain) cost change across pulse. -/
theorem cross_step (y : e.State) {L B} {w : Crossing e.g}
    (hL : e.Low L) (hB : e.High B) (hw : Crossing.OK P.sig.good L B w)
    {a s : ℝ} (ha : 0 ≤ a) (ha' : a ≤ Real.log e.k) (hs : 0 ≤ s)
    {j : ℕ} (hj : j = 1 ∨ j = 2) :
    w.cost (w.after (y.pulse a) y.y) (e.showGas (e.cooled j s)) (e.test (keeps y.p)) ≤
      w.cost (w.beam.flag y.y) (e.showGas (e.cooled j (s + P.Δ a))) (e.test y.p)
      + (e.tailFee (s + P.Δ a) - P.Δ a)
      + e.chunk a (s + P.Δ a) * P.weight w.p := by
  have := h.nt
  have rank := (Beam.Upright.rank (b := w.beam) ⟨hw.rk_cut⟩).trans h.sound.board_rank
  have d := P.Δ_pos a
  have g := (PriceAPI.get h.valid y.p w.screen).cost (w.beam.flag y.y)
    (e.scalar 0 (-a)) (e.cooled j (s + P.Δ a)) (e.row .high w.high)
    (e.row .low w.low) h.cycle_pos d.le
  have after :
      w.after (y.pulse a) y.y = strike e.c y.p w.screen (w.beam.flag y.y)
        (e.scalar 0 (-a)) (e.row .high w.high) e.cycle (P.Δ a) := by
    unfold Crossing.after Pulse.single Pulse.finish
    simp only [State.pulse, interp_one]
    rfl
  rw [← after, warm_cooled, price, price, rank, one_mul, one_mul, one_mul,
    h.plain_step j s (P.Δ a)] at g
  change w.cost _ _ (e.test (keeps y.p)) + _ ≤ w.cost _ _ (e.test y.p) + _ + _ at g
  linarith only [g, h.shear hL hB hw ha ha' (add_nonneg hs d.le) hj]

end Healthy
end Station

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
