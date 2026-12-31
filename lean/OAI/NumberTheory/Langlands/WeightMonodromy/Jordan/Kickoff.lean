module

public import OAI.NumberTheory.Langlands.Tile.Lines
public import OAI.NumberTheory.Langlands.Tile.Erase
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Upper
import OAI.NumberTheory.Langlands.ErasePairing
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Tests
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Sight
import Mathlib.Tactic.LinearCombination

/-!
# Low erasure at one sheet: precise pairing lower bound

Using the actual negative erasure reading point (bounded). Crucial when
pairing with growing box tests.

-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Tape

open LinearAlgebra.Langlands

variable {I : Tags} {T : Tube.{0}}
variable {S : Spindle} {d : Dial}

@[expose] public section

variable (t : Tape S d)

/-- Low erasure negative score. -/
def needle (X : Sheet T t.paper I) (u : t.Rows I) : Pt T :=
  X.ev (dark (fun n i => (t n).lo.erase (d.κ n) (u n i)))

def SharpCol (u : t.Rows I) : Prop := ∀ n i, PrimitiveVec ((t n).short (u n i))

variable {t} {u : t.Rows I}

lemma SharpCol.diag (h : t.SharpCol u) (X : Sheet T t.paper I) :
    t.needle X u ⬝ t.needle X u = d.cost t.low := by
  change _ = sn (t.pad.rate * t.low)
  rw [needle, X.diag (budget_dark _), ← X.value_plain]
  apply congrArg X.price
  funext n i
  exact ((t n).lo.energy_erase (h n i)).trans (log_card_fun ..)

lemma SharpCol.bd (h : t.SharpCol u) (X : Sheet T t.paper I) :
    Bd (t.needle X u) := by
  rw [bd_iff, h.diag]
  exact t.limited_low

lemma SharpCol.back (h : t.SharpCol u) (X : Sheet T t.paper I) :
    t.needle X u ⬝ X.back = d.cost t.low :=
  (X.dark_back _).trans (h.diag X)

end

open _root_.Filter Topology
variable (t : Tape S d)

private lemma error_mass (C B : ℝ) :
    t.paper.mass (fun n =>
      let D := C * t.pad.total.cost n
      relabelConst * (D + Real.sqrt (D * (t.pad.count n * (B * d.n n))))) = 0 := by
  apply sn_zero_of_tendsto
  have h : Tendsto (fun n => C * (d.rate n * d.unit.cost n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using! d.unit_tendsto.const_mul C
  have l := (h.add ((h.mul_const B).sqrt)).const_mul relabelConst
  rw [zero_mul, Real.sqrt_zero, add_zero, mul_zero] at l
  apply l.congr
  intro n
  let r := t.paper.rate n
  let D := C * t.pad.total.cost n
  have hr : r * t.pad.count n = d.rate n :=
    div_mul_cancel₀ _ (t.pad.count_pos n).ne'
  have h1 : C * (d.rate n * d.unit.cost n) = r * D := by
    rw [← hr, mul_assoc, mul_left_comm]
    rfl
  have h2 : B = r * (t.pad.count n * (B * d.n n)) := by
    rw [← mul_assoc, hr, mul_left_comm, d.rate_mul, mul_one]
  change _ = r * (relabelConst * (D + _))

  rw [h1]
  conv_lhs => rw [h2]
  rw [mul_mul_mul_comm r D, ← sq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (t.paper.rate_pos n).le, ← mul_add, mul_left_comm]

variable {t} {u : t.Rows I} (X : Sheet T t.paper I)

private lemma needle_pair (h : t.SharpCol u) {A : Pack t.pad I} (ha : Good A) :
    0 ≤ t.needle X u ⬝ X.pos A + X.value (fun n i => ((t n).lo.col (u n i)).drift (A n i)) := by
  obtain ⟨C₀,hc,hs⟩ := ha.hides
  let C := max 1 (max C₀ (Real.log S.c.carry))
  have hone : 1 ≤ C := le_max_left ..
  obtain ⟨B,hB,hb⟩ := t.bound_high
  apply le_trans (b := -t.paper.mass _) (by rw [error_mass t C B, neg_zero])
  unfold needle Sheet.pos
  rw [X.pair (budget_dark _) (budget_lit _), ← X.rate, ← map_neg]
  change _ ≤ _ + X.avg _
  rw [← map_add]
  apply X.mono
  intro n i m
  let D := C * t.pad.total.cost n
  have ht : t.pad.count n ≤ t.pad.total.cost n :=
    le_mul_of_one_le_right (t.pad.count_pos n).le (d.unit.one_le n)
  have ht' : t.pad.total.cost n ≤ D := le_mul_of_one_le_left (t.pad.total.nonneg n) hone
  have hd := (t.pad.digit n).trans (ht.trans ht')
  have hp : 0 < D := (t.pad.count_pos n).trans_le (ht.trans ht')

  have hl : t.pad.count n * (t n).lo.loss ≤ D := by
    rw [mul_comm]
    exact mul_le_mul (((t n).lo_loss.trans (le_max_right C₀ _)).trans (le_max_right 1 _))
      ht (t.pad.count_pos n).le (zero_le_one.trans hone)
  have hr := (hs n i).trans (show C₀ * _ ≤ 17 * D from
    (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..))
      (t.pad.total.nonneg n)).trans (le_mul_of_one_le_left hp.le (by norm_num)))
  have hest := (t n).lo.pairing_erase d.pages m.sparse (h n i) hd hl hr
  unfold copies at hest
  rw [Body.drift_copies] at hest
  apply le_trans _ (abs_le.mp hest).1
  dsimp only [Pi.neg_apply]
  rw [neg_le_neg_iff, mul_left_comm (m.book.rate), ← mul_assoc relabelConst]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((t.low_high n).trans (hb n)) (t.pad.count_pos n).le) hp.le)))
      (mul_nonneg relabelConst_pos.le m.book.rate_nonneg)

public lemma SharpCol.pos (h : t.SharpCol u) {A : Pack t.pad I} (ha : Good A)
    (hc : Cheap d.unit (fun n i => ((t n).lo.col (u n i)).drift (A n i))) :
    0 ≤ t.needle X u ⬝ X.pos A :=
  (needle_pair X h ha).trans (add_le_of_nonpos_right (X.value_nonpos hc))

public lemma SharpCol.safe (h : t.SharpCol u) {A : Pack t.pad I} (ha : Good A) :
    0 ≤ t.needle X u ⬝ X.neg A := by
  rw [needle, Sheet.neg, X.dark_dark, ← needle, ← Sheet.pos, h.diag X]
  refine (needle_pair X h ha).trans (add_le_add le_rfl ?_)
  change _ ≤ sn (t.pad.rate * t.low)
  rw [← X.value_plain, ← sub_nonpos, ← map_sub]
  refine X.value_nonpos (Cheap.of_bdd (Real.log S.c.carry) (fun n i => ?_))
  rw [Pi.sub_apply, Pi.sub_apply, plain, sub_le_iff_le_add', Tile.col]
  exact (Body.drift_le_vol ..).trans (((Body.vol_push_le ..).trans (Tile.patch_vol_le _)).trans
    (add_le_add le_rfl (t n).lo_loss))

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Tape

end

/-!
# Low erasures in the start arena

Use low erasures as states. They pass high requirements via
edge layouts, the trace box condition, and precise pairing against
box-test bodies. Also pair nonnegatively against arbitrary negative
body tests, yielding saturation.

In the short-prefix case, both frames refer to the same prefix.
Then the low aggregate is opposite prefix.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {S : Spindle} {d : Dial} {t : Tape S d} {b : Run}
variable {T : Tube.{0}}

namespace Program

variable (p : Program t b) (X : Start T t.pad b)

def lowScore (i : S.ι) : Pt T :=
  t.needle (X.lo (p.low i)) (p.col i)

lemma sharpCol (i) : t.SharpCol (p.col i) := fun n _ => (p.ok n).low.primitive ..

lemma bd_low (i) : Bd (p.lowScore X i) := (p.sharpCol i).bd _

lemma low_back (i) :
    p.lowScore X i ⬝ X.root.back = d.cost t.low :=
  ((X.toRoot _).back.pr' (p.bd_low X i)).trans ((p.sharpCol i).back _)

lemma low_face (i) :
    0 ≤ p.lowScore X i ⬝ X.root.flag t.pref + p.lowScore X i ⬝ X.root.back := by
  rw [p.low_back, ((X.toRoot (X.low (p.low i))).flag _).pr' (p.bd_low X i)]
  have h := (p.sharpCol i).safe (X.lo _) (good_blanket t.pref)
  rw [Tape.needle, Sheet.neg, Sheet.dark_dark, ← Tape.needle, (p.sharpCol i).diag] at h
  exact h

section

variable (i : S.ι) (h : b.High)

private abbrev src : Route (b.Edges (p.low i) h) (b.L (p.low i)) := fun _ w => w.val.1
private abbrev dst : Route (b.Edges (p.low i) h) (b.H h) := fun _ w => w.val.2

private lemma across {v : Ink t.paper (b.H h)} (hv : Budgeted v) :
    p.lowScore X i ⬝ (X.hi h).ev v =
      let Y := X.sheet (X.edge (p.low i) h)
      t.needle Y (along (p.src i h) (p.col i)) ⬝ Y.ev (along (p.dst i h) v) :=
  (((X.finer (X.right _ _)).near hv).pr' (p.bd_low X i)).trans
    ((X.finer (X.left _ _)).pair (budget_dark _) (hv.along _))

lemma low_pass (r : ℕ → ℝ) (hr : p.radius h ≤ r) :
    0 ≤ p.lowScore X i ⬝ (X.hi h).pos (t.crate (p.row h) r) := by
  rw [Sheet.pos, p.across X i h (budget_lit _)]
  have nonneg := (p.radius_nonneg h).trans hr
  let u := along (p.dst i h) (p.row h)
  refine Tape.SharpCol.pos _ (fun _ _ => p.sharpCol i _ _) (t.soft_crate u nonneg).good ?_
  refine t.drift _ u (fun n _ => r n) (fun n w => ?_) (fun n _ => nonneg n)
  exact Reel.LinkTest.mono ((p.ok n).basic.trace _ i _ _ w.property) (hr n)

lemma low_safe {A} (ha : Good A) : 0 ≤ p.lowScore X i ⬝ (X.hi h).neg A := by
  rw [Sheet.neg, p.across X i h (budget_dark _)]
  exact Tape.SharpCol.safe _ (fun _ _ => p.sharpCol i _ _) (ha.along (p.dst i h))

end

lemma low_primed (i) : p.Primed X.toEarly (p.lowScore X i) := by
  refine Ready.primed ?_ (p.low_face X i)
  exact ⟨p.bd_low X i, p.low_pass X i, fun _ _ ha _ => p.low_safe X i _ ha⟩

lemma low_pref (i) :
    p.lowScore X i ⬝ X.root.flag t.pref = -d.cost t.low :=
  (eq_neg_of_add_eq_zero_left (p.low_primed X i).sat.eq).trans (congrArg Neg.neg (p.low_back X i))

private def coHyp (i) : Read t.paper (b.L (p.low i)) :=
  fun n w => ((t n).lo.preStripe (d.κ n) S.ι).coHyp ((t n).short (p.col i n w))

private lemma coHyp_play (i) :
    Near (p.lowScore X i + X.root.flag t.short)
      ((X.lo (p.low i)).ev (lit (p.coHyp i))) := by
  refine (Near.add .rfl ((X.toRoot (X.low (p.low i))).flag _)).trans ?_
  refine (X.lo (p.low i)).near_add (budget_dark _) (budget_lit _) (budget_lit _)
    (fun n w m => ?_)
  change coneAdd _ (m.book (signal t.short n w).point) = _
  rw [t.signal_short]
  exact (t n).lo.erase_add_pre m.book (p.sharpCol i n w)

private lemma low_concert :
    Concert S.K .col (J := oneTag) (fun _ _ _ => ()) ⊥ (signal t.short) p.coHyp := by
  refine ⟨p.k, fun n => (t n).o, fun n => (p.ok n).low_depth, fun n j => ?_⟩
  obtain ⟨g,hg,h⟩ := (p.ok n).low.approx
  exact ⟨(t n).lo.preStripe (d.κ n) S.ι, rfl,
    (Tile.full_preStripe ..).trans (t.signal_short n j).symm,
    g,hg,fun i w _ => ⟨_, h i w, rfl⟩⟩

lemma low_balance (z : Pt T) (hz : Bd z) :
    (∑ i, p.lowScore X i ⬝ z) + z ⬝ X.root.flag t.short ≤ 0 := by
  have h := X.framed (fun i => X.arrow_center (X.low (p.low i))) p.low_concert
    le_rfl le_rfl 0 0 hz
  simp only [bill, zero_pt, add_zero, smul_pt_zero] at h
  have hb : Near (X.root.ev (lit ⊥)) 0 := by
    rw [← scan_top (P := t.pad)]
    exact X.root.pos_top
  have h2 : (∑ i, (p.lowScore X i ⬝ z + z ⬝ X.root.flag t.short)) ≤
      z ⬝ ((Fintype.card S.ι - 1) • X.root.flag t.short) := by
    have he := hb.add (.refl ((Fintype.card S.ι - 1) • X.root.flag t.short))
    rw [zero_add] at he
    apply le_trans _ (h.trans_eq (he.pr' hz))
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [pr_comm _ z]
    exact (pr_add ..).trans_eq ((p.coHyp_play X i).pr' hz)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    pr_smul, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h2
  linear_combination h2

lemma opposite (flush : t.Flush) :
    Near (bary (p.lowScore X) + X.root.flag t.pref) 0 := by
  have eq : t.short = t.pref := funext flush
  refine Fence.bary_opposite (F := p.fence X.toEarly) (fun i => (p.low_primed X i).sat) ?_ ?_
  · change (∑ i, p.lowScore X i ⬝ X.root.flag t.pref) = -(X.root.flag t.pref ⬝ X.root.flag t.pref)
    simp_rw [p.low_pref]
    rw [X.root.flag_diag, ← eq, t.weight_short, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_neg]
  · simpa only [eq] using! p.low_balance X

section
variable {G : Track} (L : Launchpad G t.pad b)

def start : Pt G.T1 := G.g1 (bary (p.lowScore L.start))

lemma start_primed : p.Primed L.anchor (p.start L) :=
  (primed_bary (p.low_primed _)).copy L.move

lemma start_opposite (flush : t.Flush) :
    Near (p.start L + L.anchor.root.flag t.pref) 0 := by
  have h := (primed_bary (p.low_primed _)).sat.translate_map (p.fence_copy L.move) 1
  rw [one_pt, one_pt] at h
  exact h.symm.trans (((p.opposite _ flush).map G.g1).trans G.g1.near_zero)

end
end Program

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
