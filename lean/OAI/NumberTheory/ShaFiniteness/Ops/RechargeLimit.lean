module

public import OAI.NumberTheory.ShaFiniteness.Ops.SpinGrading
public import OAI.NumberTheory.ShaFiniteness.Ops.Tests

/-!
# Second charge estimates in the limit

The crucial comparison. Given a fixed fresh simple experiment, our
hypothesis `test` tests the recharged bin degrees at gradings
of a sequence of state cuts. It asks only for a total lower bound;
this will also guarantee the sequence represents nice cuts on
both outputs.

After reconstruction we test against the price of the graded
experiment and obtain a pairing inequality involving that same
bound. We then specialize to the two tests from `Ops.Recharge`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Model.Spin
open OAI.NumberTheory.HeckeWeil.AR Ops OAI.NumberTheory.RankCircuits Filter Topology Pack
variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    {S : Model D} {e : ℕ ↪ ℕ} {p q : Nat.Primes}
variable [PriceTheory]
    {Q : VPlace D.K q → S.State} {H : S.states}
    (s : S.Spin e p Q H)

section
variable (F : S.Fresh e p) (i : Bool)

def second (x : ℕ → S.states) (n) (j) :=
  (s.t n).score j ((s.t n).after F j) (s.seq x n j)

/-- Pack history for second charge. -/
def charge : (s.pack i).Hist :=
  F.g.rounds fun v k => s.restrict i (s.flat (cut (F.Q v) (F.g k.succ)))

lemma valid (hp : Unram D.K p) : (s.pack i).Valid (s.charge F i) :=
  valid_rounds hp _ (fun v _ => (s.lower_level (F.level v _)).bounded i)

lemma run (k : (s.pack i).I) :
    (s.pack i).run (s.charge F i) k = ((s.t k.1).after F k.2.val : S.tape.Hist) := by
  rw [Pack.run, charge, Levels.instCut_rounds]
  exact (Levels.instCut_moves F.g F.Q (fun W => ((s.t k.1).gr k.2.val W).val)).symm

lemma score (x n) : (s.pack i).score (s.charge F i) (s.restrict i (s.seq x)) n =
    ∑ j ∈ s.sel i n, s.second F x n j := by
  rw [Pack.score, ← s.sum_pack]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [run]; rfl

end

namespace Duo
variable {s} {M : Menu} (d : s.Duo M) (hp : Unram D.K p) (F : S.Fresh e p)

lemma lift_charge (i) :
    (s.charge F i).instCut (d.r i).lift =
      (d.out i).charges F.g (d.grading.G i ∘ F.Q) := by
  refine (d.r i).lift_rounds _ _ (fun v k => ?_)
  exact congrArg Subtype.val (d.grading.cut_G i (F.Q v) (F.g k.succ)).symm

include hp

lemma local_bound (i) {x a b} (tx : Tendsto x atTop (𝓝 a)) (h : s.Lower (s.seq x) b) :
    ∃ c, Tendsto (fun n => ∑ j ∈ s.sel i n, s.second F x n j) ultra (𝓝 (s.m i * c)) ∧
      c ≤ pair (d.grading.localY F.Q i) (d.grading.G i (indic a)) -
        F.g.hi * len (d.g i a) := by
  obtain ⟨v,t,le⟩ := (d.r i).deg (h.bounded i) (s.valid F i hp)
  refine ⟨(s.m i)⁻¹ * v, ?_, ?_⟩
  · rw [mul_inv_cancel_left₀ (s.pos i).ne']
    exact t.congr (s.score F i x)
  have e : (d.r i).lift (s.restrict i (s.seq x)) = (d.g i a).val := d.lift_seq i tx
  rw [d.lift_charge, e] at le
  refine ((inv_mul_le_iff₀ (s.pos i)).mpr le).trans ?_
  have su v : F.g.Supports ((d.grading.G i ∘ F.Q) v) :=
    (F.supports v).push (d.grading.g_push i)
  rw [d.grading.G_indic]
  apply le_sub_iff_add_le.mpr
  exact ((d.out i).bid_eq su ((d.out i).adm (d.g i a))).symm.trans_le
    ((d.out i).bid_le hp (fun v => (su v).simple) (e ▸ d.nice_lift i h))

lemma transfer {x a} (tx : Tendsto x atTop (𝓝 a))
    (nice : ∀ n, S.Nice ((x n : S.states).val))
    {A b} (t : Tendsto A atTop (𝓝 b))
    (test : ∀ n, A n ≤ ∑ j, s.second F x n j) :
    b ≤ pair (d.grading.Y F.Q) (d.grading.allG (indic a)) - F.g.hi * len a := by
  have h : s.Lower (s.seq x) b :=
    ⟨s.inside _, fun n j => (s.t n).nice_gr (nice n) j, A, t, fun n =>
      (test n).trans (Finset.sum_le_sum fun j _ =>
        (s.t n).score_le j _ ((s.inside x).lo n j))⟩
  choose c tc le using fun i => d.local_bound hp F i tx h
  refine (le_of_tendsto_of_tendsto' (t.mono_left ultra_le) (s.combine tc) test).trans ?_
  rw [d.grading.rhs, ← d.grading.len_eq a, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm F.g.hi, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (le i) (s.wt_pos i).le
lemma mixed : d.grading.MixedTest p Q := by
  intro f r
  let a : S.states := cut (S.price f.Q) r
  have nice : S.Nice a := S.nice_cut_price_simple hp f.simple r
  dsimp only
  rw [← S.bid_cut_price hp f.simple]
  apply sub_le_iff_le_add.mp
  apply sub_le_sub_iff_right (f.g.hi * len a) |>.mp
  exact d.transfer hp f tendsto_const_nhds (fun _ => nice)
    (((tendsto_const_nhds.add (s.tends_pay _)).sub (s.upper.pair tendsto_const_nhds)).sub
      tendsto_const_nhds) (fun n => (s.t n).second_lower f nice)

lemma jointTest {Q : VPlace D.K p → S.State} {s : S.Spin e p Q H} (d : s.Duo M) :
    d.grading.JointTest Q := by
  intro f r
  have cp := S.continuous_price hp
  have c : Continuous (fun R => S.joint R f.Q) := by unfold joint; fun_prop
  have t := (c.tendsto _).comp s.approx
  obtain ⟨v,tv⟩ := exists_tendsto_cut t r
  have simple n w := ((s.t n).simple w).cadd (f.simple w)
  have nice n := S.nice_cut_price_simple hp (simple n) (v n)
  have u := (continuous_ind.tendsto _).comp tv
  apply sub_le_iff_le_add.mp
  exact (sub_le_sub_iff_right _).mp (d.transfer hp f tv nice
    (((t.pair u).sub (s.upper.pair u)).sub (tv.len.const_mul _)) (fun n => by
      have h := (s.t n).second_joint f (nice n)
      rw [S.bid_cut_price hp (simple n)] at h
      exact h))

end Duo
end OAI.NumberTheory.ShaFiniteness.Model.Spin
