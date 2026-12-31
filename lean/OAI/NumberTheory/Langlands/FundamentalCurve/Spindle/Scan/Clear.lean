module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scan.Plain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PortAPI
import OAI.Combinatorics.Langlands.StableFilter
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree

/-!
# Totally bounded plain orbits have clear lifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith Filter Topology


namespace Scan

open Combinatorics.Langlands

private theorem near_best {L : Type} [Lattice L] [BoundedOrder L] [Ranked L]
    [MetricSpace L] [RankMetric L] [RankCC L] (d : Degree L) (h : ∀ x, d x ≤ 0) (x : L) :
    ∃ b, d b = 0 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in comap d.toFun (𝓝 0), dist x b ≤ dist x y + ε := by
  let p := comap d.toFun (𝓝 0)
  have hp : p.NeBot := by
    have t : Tendsto d.toFun (pure ⊥) (𝓝 0) := by
      rw [← d.bot]; exact tendsto_pure_nhds ..
    exact NeBot.mono (by infer_instance) (map_le_iff_le_comap.mp t)
  have hs : LatticeStable p := by
    simpa using LatticeStable.top.focus d.supermod
      (limsup_le_of_le (h := Eventually.of_forall h)) (by simp)
  let f : L → EReal := fun y => ↑(-dist x y)
  have hc : Continuous f := continuous_coe_real_ereal.comp
    ((continuous_const.dist continuous_id).neg)
  have hf : Supermodular f := by
    intro a b
    dsimp only [f]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      ← neg_add, ← neg_add, neg_le_neg_iff]
    simp only [RankMetric.dist_eq_rdist]
    simpa using rdist_sup_add_rdist_inf x x a b
  have u : limsup f p ≤ 0 := limsup_le_of_le (h := Eventually.of_forall
    (fun y => EReal.coe_nonpos.mpr (neg_nonpos.mpr dist_nonneg)))
  obtain ⟨b,hb,m⟩ := hs.exists_cluster_limsup_le hf hc.upperSemicontinuous
    (u.trans_lt (by simp)).ne
  refine ⟨b, (h b).antisymm (le_eval_of_cluster hb (d.upperSemicontinuous b)
    tendsto_comap), fun ε e => ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt (m.trans_lt (show f b < ↑(-dist x b + ε)
    from EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ e)))] with y hy
  have t : -dist x y < -dist x b + ε := EReal.coe_lt_coe_iff.mp hy
  linarith

variable {R : Arith} [R.NeutralTensor]
  {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

private def tick (G : Type) [Group G] (n : ℕ) : TimeGroup G :=
  (Multiplicative.ofAdd (-n : ℝ), 1)

private theorem one_point (w : Window D) {A : R.N} (p : D.sub.sys.pred A) :
    ∃ b : Sb A, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      dist (D.sub.incl p) (R.nGen.sub b) ≤
        dist p (D.action.act (tick G n) p) + ε := by
  have : R.Coherent := w.reg.coherent
  obtain ⟨B,hB,m⟩ := near_best (R.ofN A).degree (R.neutral_ofN A).nonpos (D.sub.incl p)
  obtain ⟨b,rfl⟩ := (R.exists_sub_nGen_iff A B).mpr hB
  refine ⟨b, fun ε e => ?_⟩
  obtain ⟨q,hq,dq⟩ := (w.reg.dense A).exists_dist_lt p (half_pos e)
  let x (n : ℕ) (q : D.sub.sys.pred A) := D.action.act (tick G n) q
  let d := (R.ofN A).degree
  have t : Tendsto (fun n => D.sub.incl (x n q)) atTop (comap d.toFun (𝓝 0)) := by
    refine tendsto_comap_iff.mpr ?_
    have r : Tendsto (fun n => (tick G n).scale) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have h := EReal.Tendsto.mul_const (EReal.tendsto_coe.mpr r) (.inr hq)
      (.inr (d.ne_top (D.sub.incl q)))
    rw [EReal.coe_zero, zero_mul] at h
    exact h.congr fun n => (w.scales _ q).symm
  filter_upwards [t.eventually (m _ (half_pos e))] with n hn
  refine hn.trans ?_
  change dist p (x n q) + ε / 2 ≤ dist p (x n p) + ε
  have r : dist (x n p) (x n q) = dist p q := (D.action.act _).dist_app _ _
  linarith [dist_triangle p (x n p) (x n q)]

private theorem pair {A : Type} [MetricSpace A] {s : Set A} (h : TotallyBounded s)
    (f : ℕ → A) (hf : ∀ n, f n ∈ s) (ε : ℝ) (e : 0 < ε) :
    ∃ n m, 0 < m ∧ dist (f n) (f (m+n)) < ε := by
  obtain ⟨t,ht,H⟩ := Metric.totallyBounded_iff.mp h _ (half_pos e)
  have := ht.fintype
  have g (n) : ∃ x : t, dist (f n) x.val < ε/2 := by
    obtain ⟨x,k,d⟩ := Set.mem_iUnion₂.mp (H (hf n))
    exact ⟨⟨x,k⟩, d⟩
  choose a da using g
  obtain ⟨n,k,hk,y⟩ : ∃ n k, n < k ∧ a n = a k := by
    by_contra! w
    have : Function.Injective a := fun n m E => le_antisymm
      (not_lt.mp fun u => w _ _ u E.symm) (not_lt.mp fun u => w _ _ u E)
    exact @not_finite ℕ _ (Finite.of_injective _ this)
  refine ⟨n,k-n,by omega,?_⟩
  rw [Nat.sub_add_cancel hk.le]
  refine (dist_triangle _ (a n).val _).trans_lt ?_
  nth_rw 2 [y]
  rw [dist_comm _ (f k)]
  exact (add_lt_add (da n) (da k)).trans_eq (add_halves _)

private theorem tick_gap {A : R.N} (p : D.sub.sys.pred A) (m n : ℕ) :
    dist (D.action.act (tick G n) p) (D.action.act (tick G (m+n)) p) =
      dist p (D.action.act (tick G m) p) := by
  have h : tick G (m+n) = tick G m * tick G n := by
    unfold tick
    rw [Nat.cast_add, neg_add]
    simp
  rw [h, D.action.act_mul_app, WireSys.Emb.dist_app]

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] {X : Clear U R}

theorem clear (w : Window D) {K : Sb (amber U R X)} (h : Plain D K)
    (tb : TotallyBounded (Set.range fun z => turn D z K)) : ClearCut K := by
  obtain ⟨p,rfl⟩ := h
  choose b h using fun i => one_point w (p i)
  let x (i) : Sb ((amber U R X).rep i) := D.sub.incl (p i)
  let y (i) : Sb ((amber U R X).rep i) := R.nGen.sub (b i)
  refine (clearCut_iff _).mpr ⟨b, Eq.symm (dist_le_zero.mp (le_of_forall_pos_le_add ?_))⟩
  intro ε e
  choose N hN using fun i => eventually_atTop.1 (h i _ (half_pos e))
  let z n i := tick G (n * N i)
  let f n i : Sb ((amber U R X).rep i) := D.sub.incl (D.action.act (z n i) (p i))
  obtain ⟨n,m,r,d⟩ := pair tb (fun n => (rawPlan U R).sub (amber U R X) (f n))
    (fun n => ⟨z n, (moved.mp (moved_path p (z n))).2⟩) _ (half_pos e)
  have le (i) : dist (x i) (y i) ≤ dist (f n i) (f (m+n) i) + ε/2 := by
    change _ ≤ dist (D.action.act (tick G (n*N i)) _) (D.action.act (tick G ((m+n)*N i)) _) + _
    rw [add_mul, tick_gap]
    exact hN i _ (Nat.le_mul_of_pos_left _ r)
  refine (le_of_tendsto_of_tendsto' (sub_dist (X := amber U R X) x y)
    ((sub_dist (X := amber U R X) (f n) (f (m+n))).add_const (ε/2)) le).trans ?_
  rw [zero_add]
  exact (add_le_add_left d.le _).trans_eq (add_halves _)

end Scan

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
