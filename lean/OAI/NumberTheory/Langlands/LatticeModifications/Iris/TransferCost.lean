module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Cord.Thrifty.Thrift
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Exact
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Wires

/-!
# Transfer from a wire into a powered wire

Comparison of units and framed prices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Filter
open scoped Ac

variable {I : Type} {d : Desk I} {X Y E : Cord d}

namespace Cord

lemma Thrifty.delay (k : X.Thrifty) (t : ℝ) {P Q : X.Cut}
    (pq : X.Below P Q) : X.Below (X.delay t P) (X.delay t Q) :=
  k.of_le ((k.mono (.of_forall fun _ => Mor.gap_push ..)).trans (le_of_eq pq))

lemma Thrifty.meet_le (k : X.Thrifty) {J : Type*} (s : Finset J) (f g : J → X.Cut)
    (h : ∀ j ∈ s, X.Below (f j) (g j)) :
    X.Below (s.inf f) (s.inf g) :=
  k.meet s g fun j hj =>
    k.chain (k.below (.of_forall fun i => show (s.inf f) i ≤ f j i from
      Finset.inf_le (f := f) hj i)) (h j hj)

lemma Thrifty.meet_close (k : X.Thrifty) {J : Type*} (s : Finset J) (f g : J → X.Cut)
    (h : ∀ j ∈ s, X.Close (f j) (g j)) :
    X.Close (s.inf f) (s.inf g) :=
  ⟨k.meet_le _ _ _ fun j hj => (h j hj).1, k.meet_le _ _ _ fun j hj => (h j hj).2⟩

lemma Thrifty.exchange (P Q : X.Cut) :
    X.loss P Q = X.loss ⊤ Q - X.loss ⊤ P + X.loss Q P := by
  unfold loss Desk.price
  rw [← Bud.lot_sub, ← Bud.lot_add]
  congr 1
  funext i
  rw [← sub_div, ← add_div]
  congr 1
  simp only [Pi.top_apply,gap,top_inf_eq,inf_comm (Q i)]
  abel

lemma Thrifty.slice (k : d.Open) {t r : ℝ} (ht : 0 ≤ t) (w : X.Weighs r) :
    X.loss ⊤ (X.slice t) = d.bill (t*r) := by
  apply (Bud.lot_eq_bill _).mpr
  refine (w.gross.const_mul t).congr' ?_
  filter_upwards [k.deep t, k.pos] with i hi p
  have g : gap ((⊤ : X.Cut) i)
      (X.slice t i) = d.scale i * t * (d.g i).rank (X.wire i) := by
    change gap ⊤ ((tau _ _).push ⊤) = _
    rw [Mor.push_top, TauDepth.tau_range]
    exact Gadget.colength_slice _ (mul_nonneg p.le ht) hi _
  rw [g,mul_assoc,mul_div_mul_left _ _ p.ne',mul_div_assoc]

lemma Thrifty.delay_send (f : X.Arr Y) (t : ℝ) (P : X.Cut) :
    X.send Y f (X.delay t P) = Y.delay t (X.send Y f P) := by
  funext i
  simp only [send, Cord.delay, Palet.map, ← Mor.seq_push, tau_nat]

lemma Thrifty.delay_frame (X E : Cord d) (t : ℝ) (P : X.Cut) :
    (X*E).delay t (X.frame E P) = X.frame E (X.delay t P) :=
  funext fun i => ((d.g i).shift_rect ..).symm

end Cord

structure TransferCost (X Y E : Cord d) : Prop where
  source : X.Thrifty
  goal : Y.Thrifty
  size : E.Pos
  rank : ∀ᶠ i in d.U.f, (d.g i).rank (E.wire i) = E.unit i
  ratio : ∃ c : ℝ, ∀ᶠ i in d.U.f, (Y*E).unit i = X.unit i * c

namespace TransferCost

variable (k : TransferCost X Y E)
include k

lemma target : (Y*E).Thrifty := by
  filter_upwards [k.goal,k.size] with i g s
  exact (mul_assoc ..).symm.trans_gt (mul_pos g s)

lemma frame_loss (P Q : Y.Cut) :
    (Y*E).loss (Y.frame E P) (Y.frame E Q) = Y.loss P Q := by
  apply Bud.lot_congr
  filter_upwards [k.size,k.rank] with i s r
  change gap ((d.c i).wr (P i) (E.wire i)) ((d.c i).wr (Q i) (E.wire i))
    / (d.scale i * (Y.unit i * E.unit i)) = _
  rw [Epic.gap_wr (g := d.yr i), ← mul_assoc]
  exact congrArg₂ (· / ·) (congrArg _ r) rfl |>.trans (mul_div_mul_right _ _ s.ne')

lemma frame {P Q : Y.Cut} (h : Y.Below P Q) :
    (Y*E).Below (Y.frame E P) (Y.frame E Q) :=
  (k.frame_loss P Q).trans h

lemma gc {f : X.Arr (Y*E)} {P Q} (h : (Y*E).Below (X.send _ f P) Q) :
    X.Below P (X.pre _ f Q) := by
  obtain ⟨c,hc⟩ := k.ratio
  rw [Cord.Below, ← smul_zero c, ← show (Y*E).loss _ _ = 0 from h]
  unfold Cord.loss Desk.price
  rw [← Bud.lot_smul]
  apply Bud.lot_congr
  filter_upwards [k.target,hc] with i t ci
  have p : c ≠ 0 := by
    intro eq
    exact t.ne' (by rw [ci,eq,mul_zero,mul_zero])
  rw [ci, ← mul_assoc, ← mul_div_assoc, mul_comm c, mul_div_mul_right _ _ p]
  exact congrArg (· / _) (Mor.gap_gc ..).symm

lemma pre (f : X.Arr (Y*E)) {P Q} (h : (Y*E).Below P Q) :
    X.Below (X.pre _ f P) (X.pre _ f Q) :=
  k.gc (k.target.chain (k.target.below (.of_forall fun _ => Mor.push_le_iff.mpr le_rfl)) h)

end TransferCost

variable {J : Type*}

/-- Landing arrows with a pair of nominal masks per cell. -/
structure Projection (X Y E : Cord d) (J : Type*) where
  cells : Finset J
  run : J → X.Arr (Y*E)
  mask : J → Bool → Y.Cut

namespace Projection

variable (p : Projection X Y E J)

/-- Backing through a set of arrows, at some family of target cuts. -/
def back (T : J → Y.Cut) : X.Cut :=
  p.cells.inf fun j => X.pre _ (p.run j) (Y.frame E (T j))

def test (b : Bool) := p.back (fun j => p.mask j b)

structure Levels (W : ℝ) : Prop extends TransferCost X Y E where
  lands (j : J) : j ∈ p.cells →
    (Y*E).Below (X.send _ (p.run j) ⊤) (Y.frame E (p.mask j false))
  offset (j : J) : j ∈ p.cells →
    Y.Below (Y.delay W (p.mask j false)) (p.mask j true)

lemma back_close (k : TransferCost X Y E) {S T : J → Y.Cut}
    (h : ∀ j ∈ p.cells, Y.Close (S j) (T j)) : X.Close (p.back S) (p.back T) :=
  k.source.meet_close _ _ _ (fun j hj =>
    ⟨k.pre _ (k.frame (h j hj).1), k.pre _ (k.frame (h j hj).2)⟩)

namespace Levels

variable {p} {W : ℝ} (l : p.Levels W)
include l

lemma high : X.Below ⊤ (p.test false) :=
  l.source.meet _ _ (fun j hj => l.gc (l.lands j hj))

lemma low : X.Below (X.slice W) (p.test true) := by
  apply l.source.meet
  intro j hj
  apply l.gc
  have q := l.target.delay W (l.lands j hj)
  rw [Cord.Thrifty.delay_frame, ← Cord.Thrifty.delay_send] at q
  exact l.target.chain q (l.frame (l.offset j hj))

end Levels

lemma expense {W r : ℝ} (l : p.Levels W) (k : d.Open) (hw : 0 ≤ W) (wx : X.Weighs r)
    (read : J → Bool → Y.Cut) (h : ∀ j ∈ p.cells, ∀ b, Y.Close (read j b) (p.mask j b)) :
    X.loss ⊤ (p.back fun j => read j false) +
      X.loss (p.back fun j => read j true) (X.slice W) =
    d.bill (W*r) - X.loss ⊤ (p.test true) := by
  have e (b) : X.Close (p.back fun j => read j b) (p.test b) :=
    p.back_close l.toTransferCost fun j hj => h j hj b
  rw [l.source.congr (l.source.refl _) (e false),
      l.source.congr (e true) (l.source.refl _),
      show X.loss _ _ = 0 from l.high, zero_add, Cord.Thrifty.exchange,
      show X.loss _ _ = 0 from l.low, add_zero,
      Cord.Thrifty.slice k hw wx]

end Projection
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
