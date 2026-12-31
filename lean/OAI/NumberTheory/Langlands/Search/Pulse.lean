module

public import OAI.NumberTheory.Langlands.Search.Tile.Kits.Listen
public import OAI.NumberTheory.Langlands.Search.Packing.Tilt

/-!
# Pulse readout

In a packing probe (leaf law including some extra observable), read off
the winning scan variable, scaled to variance T². This is the observable
used in packing certificates. Its covariance with any probe variable
uses only that variable's covariance profile on the board.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search

namespace Packing.Probe
variable {Q S : Type} [CompleteLattice S] [Ranked S] {p : Finset Q}
  (D : Probe S p)

open Classical in
def answer (q : Q) : D.Var := if h : q ∈ p then D.query ⟨q,h⟩ else 0

lemma answer_of_mem {q : Q} (h : q ∈ p) : D.answer q = D.query ⟨q,h⟩ :=
  dite_eq_left h

lemma answer_obs (x : JointView p) : (fun q => D.answer q x) = get (obs x) := by
  classical
  funext q
  unfold answer get
  split <;> rfl

end Packing.Probe

namespace Tile.Kits
open _root_.MeasureTheory Wald Packing GSpace.Var

variable {g n k : ℕ} {r : Run g n k} {L : Type} [CompleteLattice L]
  (K : Kits g n k) (w : World g n L) (B : Book r) (l : r.Leaf)

def pulse (z : Query g n L → ℝ) : ℝ :=
  (T g n : ℝ) * ∑ e, spike l.shift e * K.diff w B l z (B.targetCell l e)

variable {S : Type} [CompleteLattice S] [Ranked S]
variable {K w B l} (D : Probe S ((K.leaves w B).path l))

def signalRead : D.Var :=
  (T g n : ℝ) • varPlay (K.pixel w B l D.answer) (spike l.shift)

lemma signalRead_cov (Y : D.Var) (z : Query g n L → ℝ)
    (h : ∀ i, (D.query i).cov Y = z i) :
    (signalRead D).cov Y = K.pulse w B l z := by
  rw [signalRead, pulse, cov_smul_left, varPlay, cov_sum_left]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  have hu := K.on_target B l e
  rw [cov_smul_left, pixel, diff, cov_sub_left, D.answer_of_mem (hu.head w),
    D.answer_of_mem (hu.foot w), h, h]
  rfl

lemma obs_mem (x) :
    obs x ∈ (K.leaves w B).event l ↔ K.listen w B l D.answer x ∈ r.event l := by
  rw [listen, D.answer_obs]
  rfl

lemma signalRead_spike (x) (hx : obs x ∈ (K.leaves w B).event l) :
    (T g n : ℝ)^2 + r.z ≤ signalRead D x := by
  have t := ((obs_mem D x).mp hx).2.2.1
  have p := T_pos' g n
  dsimp only at t
  rw [listen_scan, target] at t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t p.le)
  rw [mul_add, mul_div_cancel₀ _ p.ne', sq]

variable [Ranked L]

structure BoardLaw : Prop where
  cov (i j) : (D.query i).cov (D.query j) = K.kernel i.val j.val

namespace BoardLaw
variable {D} (h : BoardLaw D)
include h

lemma hears (ho : K.OK w) : K.Hears w B l D.answer where
  toOK := ho
  cov hq hq' := by rw [D.answer_of_mem hq, D.answer_of_mem hq']; exact h.cov ..

lemma query (i) :
    (signalRead D).cov (D.query i) = K.pulse w B l (fun q => K.kernel q i) :=
  signalRead_cov D _ _ fun _ => h.cov ..

variable [CutOK L]

lemma self (ho : K.OK w) (hf : Fine g n) :
    (signalRead D).cov (signalRead D) = (T g n : ℝ)^2 := by
  rw [signalRead, cov_smul_self, varPlay_cov (h.hears ho).diag,
    hf.spike_dot, overlap_self, mul_one]

lemma prob (ho : K.OK w) {m} (hm : K.Tickets r m) :
    m l ≤ D.grid.law.real (obs ⁻¹' (K.leaves w B).event l) := by
  have eq : obs ⁻¹' (K.leaves w B).event l =
      (K.listen w B l D.answer) ⁻¹' r.event l :=
    Set.ext (obs_mem D)
  rw [eq]
  exact hm.prob (h.hears ho).voice

end BoardLaw
end Tile.Kits
end OAI.NumberTheory.Langlands.Search
