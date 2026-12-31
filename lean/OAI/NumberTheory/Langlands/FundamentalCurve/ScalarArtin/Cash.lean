module

public import OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene.Fire
public import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin.PatchCost
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.ScenePack
public import OAI.NumberTheory.Langlands.Prelim
import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.RecordSize

/-! Charge scalar cells against one place budget. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin

open ArithmeticIntersections Arith Patch _root_.MeasureTheory
open scoped ENNReal

variable {B : Base} [B.Valid] [B.R.Grouping] [B.R.GroupingEval]
    (p : B.Prelim)
local notation "m" => B.artin F


include p

theorem prime_density (q : Nat.Primes) (y : (B.prime q).Eval) {f}
    (hf : InCone (m).intensity f) :
    (m).contactDepth y f = ∫⁻ z, ENNReal.ofReal (f z) ∂signal (some q) := by
  rw [p.prime_depth _ _ _ hf, sector]
  rfl

theorem depth_mean (v) {f} (hf : InCone (m).intensity f) :
    (∫⁻ y, (m).contactDepth y f ∂(B.compact v).law) =
      ∫⁻ z, ENNReal.ofReal (f z) ∂signal v := by
  cases v with
  | none =>
    rw [signal, ← archMean_eq]
    exact p.arch_depth F hf
  | some q =>
    refine (lintegral_congr (fun (y : (B.compact (some q)).Eval) => prime_density p q y hf)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]

variable [B.R.Ambient] [TotalOnKit B.R]
    {L : ℝ} {t : Tape B.P L} {l : t.Label G} (h : BeamScene l (B.artin F))

local notation "A" => a G
local notation "C" => b G

include h

private theorem budget {n} (hn : 100 ≤ n)
    {M} (hm : l.Record 20 A (C n) M) :
    IsTorsion M ∧ residual B.compact M = 0 ∧
      ∀ v, (B.compact v).total M ≤ t.mult * ((A).mass * 101 * cap v) := by
  have hd := ab_disjoint G hn
  have ok := h.patch_ok (a_good G) (b_good G n) hd
  have hf : InCone (m).intensity ((A).interaction (C n)) :=
    h.contact.cone (OrbitScene.crossing_test hd)
  refine ⟨hm.isTorsion (h.sup_kernel ok), ?_, fun v => ?_⟩
  · rw [h.record_size ok hm (isBoundedSize_residual p.coprime), p.exhausts F hf, mul_zero]
  rw [h.record_size ok hm (B.compact v).isBoundedSize_total]
  apply mul_le_mul_of_nonneg_left _ h.mult_pos.le
  have := h.contact.torsion ((A).interaction (C n))
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (mul_nonneg (a_good G).pos.le (by norm_num)) (cap_pos v).le)).mp
  rw [← Place.totalOn_univ, ← Place.lintegral_loss, p.weight,
    ENNReal.ofReal_one, one_mul, Measure.restrict_univ]
  exact (depth_mean p v hf).trans_le (signal_cost hn v)

variable [SlopeTensor B.R] [CompactSpace (B.artin F).Spec] [EvalPointKit B.R]

open BeamScene
local notation "j" => J l m 20

theorem cash (v) {ι : Type} [Fintype ι] (y : ι → (B.compact v).Eval) (x : ι → (m).Pt)
    (he : ∀ i, (m).D.restrictSpec (y i).point = (x i).toPoint)
    {U : ι → Set (m).Pt} (ho : ∀ i, IsOpen (U i)) (hd : Pairwise (Function.onFun Disjoint U))
    (hmiss : ∀ w, w ≠ v → ∀ i, OrbitScene.event (B.compact w) (U i) = ∅)
    {X} (hx : Patch.Good X) (hs : ∀ i, ∀ z ∈ tsupport X, z • x i ∈ U i)
    (fire : ∀ ε, 0 < ε → ∃ n, 100 ≤ n ∧ ∀ i, readGap (y i).point (j X (C n)) (j X A) ≤ ε) :
    (Fintype.card ι : ℝ) * X.mass ≤ 101 * cap v := by
  suffices low : ∀ ε : ℝ, 0 < ε →
      (Fintype.card ι : ℝ) * (X.mass * (t.mult * (A).mass) - ε) ≤
        t.mult * ((A).mass * 101 * cap v) by
    let f (ε : ℝ) := (Fintype.card ι : ℝ) * (X.mass * (t.mult * (A).mass) - ε)
    have le0 : f 0 ≤ _ := le_of_tendsto
      ((show Continuous f by unfold f; fun_prop).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))) (Filter.eventually_of_mem self_mem_nhdsWithin low)
    apply le_of_mul_le_mul_right _ (mul_pos h.mult_pos (a_good G).pos)
    simpa [f, mul_comm, mul_left_comm, mul_assoc] using le0
  intro ε hε
  obtain ⟨n,hn,hg⟩ := fire _ (mul_pos h.mult_pos hε)
  obtain ⟨-, -, M, hm, eq⟩ := h.spectral (h.patch_good (a_good G))
    (h.patch_good (b_good G n)) (h.patch_good hx)
  obtain ⟨ht, hr, hb⟩ := budget p h hn hm
  have : IsTorsion M := by
    rw [← (m).H.rk_eq_zero, ← ((m).horiz false).realize.raw_rk_c]
    exact ht.rk_eq
  apply le_trans _ ((h.pack p.coprime (h.good_ok (h.patch_good hx)) hx.pos v x ho hd hmiss hs hr).trans (hb v))
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  rw [← he]
  exact sub_le_comm.mp (le_of_mul_le_mul_left ((eq _).trans_le (hg i)) h.mult_pos)

end OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin
