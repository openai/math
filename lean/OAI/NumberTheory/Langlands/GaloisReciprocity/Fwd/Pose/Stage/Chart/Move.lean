module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Switch
public import OAI.NumberTheory.Langlands.Meter.MulBasic
import OAI.NumberTheory.Langlands.MeterTensor
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Gauge

/-! Pose meter of a Chart. A countable set of measurements suffices. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

namespace Chart

variable {d} (c : d.Chart) {t s r : ℝ}

abbrev bead (t s : ℝ) (i) := c.read t s (d.beads i)

def code (ts : d.Short t s) : Meter d.duo.Cut (ℕ → d.M) :=
  Meter.pi (c.bead t s) (fun _ _ => c.commute ts _ _)

open Classical in
/-- Relative move from marker at t to marker at s. -/
def move (t s : ℝ) : Meter d.duo.Cut d.Gauge :=
  if ts : d.Short t s then (c.code ts).map d.decoder d.decoder_meas else Meter.const _ 1

theorem decoder_read (ts : d.Short t s) :
    (c.code ts).Read (c.move t s) d.decoder := by
  rw [move,dite_eq_left ts]
  exact Meter.read_map ..

theorem code_read (ts : d.Short t s) (i) :
    (c.code ts).Read (c.bead t s i) (· i) :=
  Meter.pi_read ..

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {Ω : Type*} [MeasurableSpace Ω]

theorem commute_code (ts : d.Short t s) {p : Meter d.duo.Cut Ω}
    (h : ∀ i, (c.bead t s i).Commute p) : (c.code ts).Commute p :=
  Meter.commute_pi_iff.mpr fun i => by rw [code, Meter.marginal_pi]; exact h i

theorem push_marginal (ts : d.Short t s) (f : RankHom d.duo.Cut α) (i) :
    ((c.code ts).push f).marginal i = (c.bead t s i).push f :=
  ((c.code_read ts i).push f).map_eq

theorem code_pair (ts : d.Short t s) :
    (c.code ts).Joint ((c.code ts.symm).push d.swap) := by
  apply Meter.Commute.joint
  apply c.commute_code
  intro i
  apply Meter.Commute.symm
  apply Meter.commute_pi_iff.mpr
  intro j
  rw [c.push_marginal]
  exact (c.commute_swap ts _ _).symm

theorem word_read (ts : d.Short t s) :
    (c.move t s).Read (c.code ts) d.word := by
  have l := (c.code_pair ts).left
  have r := (c.code_pair ts).right
  refine ⟨d.word_emb.continuous.measurable, ?_⟩
  apply ((l.trans (c.decoder_read ts)).map ..).eq l
  let q := (c.code ts).prod ((c.code ts.symm).push d.swap)
  have good : ∀ᵐ p ∂q.measure, ∀ i j,
      d.K (p.1 i) (d.beads j) = conj (d.K (p.2 j) (d.beads i)) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    have a : q.Read (d.coord (c.bead t s i) (d.beads j))
        (fun p => d.K (p.1 i) (d.beads j)) :=
      (l.trans (c.code_read ts i)).map ..
    have b : q.Read (d.coord ((c.bead s t j).push d.swap) (d.beads i))
        (fun p => d.K (p.2 j) (d.beads i)) :=
      (r.trans ((c.code_read ts.symm j).push d.swap)).map ..
    exact (a.eq_iff (b.map conj (by fun_prop))).mp (c.transpose ts _ _)
  filter_upwards [good] with p e
  simp only [d.kernel_flip] at e
  obtain ⟨g,hg⟩ := d.gauge_of_beads _ _ e
  change d.word (d.decoder p.1) = p.1
  rw [← show d.word g = p.1 from funext hg, d.decode_word]

theorem move_read (ts : d.Short t s) (i) :
    (c.move t s).Read (c.bead t s i) (fun g => d.turn g (d.beads i)) :=
  (c.word_read ts).trans (c.code_read ts i)

theorem commute_move (ts : d.Short t s) {p : Meter d.duo.Cut Ω}
    (h : ∀ i, (c.bead t s i).Commute p) : (c.move t s).Commute p := by
  rw [move,dite_eq_left ts]
  exact (c.commute_code ts h).map_left _ _

theorem commute_push_move (ts : d.Short t s) (f : RankHom d.duo.Cut α) {p : Meter α Ω}
    (h : ∀ i, ((c.bead t s i).push f).Commute p) :
    ((c.move t s).push f).Commute p := by
  rw [move,dite_eq_left ts, Meter.push_map]
  apply Meter.Commute.map_left
  apply Meter.commute_pi_iff.mpr
  intro i
  rw [c.push_marginal]
  exact h i

theorem joint_tag₁ (ts : d.Short t s) :
    (c.move t s).Joint ((d.tag t).push d.L₁) :=
  (c.commute_move ts fun _ => c.commute_tag₁ ts _).joint

theorem joint_tag₂ (ts : d.Short t s) :
    (c.move t s).Joint ((d.tag s).push d.L₂) :=
  (c.commute_move ts fun _ => c.commute_tag₂ ts _).joint

private theorem via_tests (a : d.Gauge) {x y : d.M}
    (h : ∀ i, d.K x (d.beads i) = d.K y (d.turn a (d.beads i))) :
    d.turn a x = y := by
  have e : x = d.turn a⁻¹ y :=
    d.v.injective (d.beads_inner_ext fun i => (h i).trans <| show _ = d.K _ _ from by
      rw [← d.turn_K a (d.turn a⁻¹ y), d.turn_inv'])
  rw [e, d.turn_inv']

theorem marker (ts : d.Short t s) :
    ((c.move t s).prod ((d.tag t).push d.L₁)).Read ((d.tag s).push d.L₂)
      (fun p => d.turn p.1 p.2) := by
  have j := c.joint_tag₁ ts
  have e : ((c.move t s).prod ((d.tag t).push d.L₁)).Joint ((d.tag s).push d.L₂) := by
    apply Meter.Commute.joint
    refine (c.joint_tag₂ ts).commute.prod_left ?_ j
    exact Meter.commute_onLeft_onRight (d.tag t) (d.tag s) (Sb.pair ..)
  refine ⟨d.turn_cont.measurable, (e.left.map ..).eq e.right ?_⟩
  exact (ae_all_iff.mpr fun i => (c.pair ts _).value (e.left.trans j.right) e.right
    ((e.left.trans j.left).trans (c.move_read ts i))).mono fun _ h => via_tests _ h

/-- Connector composition law in triple tensor product. -/
theorem triangle (ts : d.Short t s) (tr : d.Short t r) (sr : d.Short s r) :
    ((c.move s r).push d.L₂₃).HasMul ((c.move t s).push d.L₁₂) ((c.move t r).push d.L₁₃) := by
  let A := (c.move s r).push d.L₂₃
  let B := (c.move t s).push d.L₁₂
  let C := (c.move t r).push d.L₁₃
  have j : A.Joint B := Meter.Commute.joint (c.commute_push_move sr _ fun _ =>
    (c.commute_push_move ts _ fun _ => c.commute_12_23 ts tr sr _ _).symm)
  have e : (A.prod B).Joint C := by
    apply Meter.Commute.joint
    refine Meter.Commute.prod_left ?_ ?_ j
    · exact c.commute_push_move sr _ fun _ =>
        (c.commute_push_move tr _ fun _ => c.commute_13_23 ts tr sr _ _).symm
    · exact (c.commute_push_move tr _ fun _ =>
        (c.commute_push_move ts _ fun _ => c.commute_12_13 ts tr sr _ _).symm).symm
  apply (e.left.trans j.left).hasMul (e.left.trans j.right) e.right
  have h := ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
    (c.triple ts tr sr _ _).value
      ((e.left.trans j.right).trans ((c.move_read ts i).push _))
      (e.right.trans ((c.move_read tr i).push _))
      ((e.left.trans j.left).trans ((c.move_read sr k).push _))
  filter_upwards [h] with p hp
  apply d.gauge_beads_ext
  intro i
  rw [d.turn_mul]
  exact via_tests _ (hp i)

end Chart

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
