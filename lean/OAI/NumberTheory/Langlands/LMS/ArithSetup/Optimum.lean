module

public import OAI.NumberTheory.Langlands.LMS.ArithSetup.Promotion
public import OAI.NumberTheory.Langlands.LMS.Cap.Vote
public import OAI.NumberTheory.Langlands.LMS.ArithSetup.ArithStrong
import OAI.Probability.Langlands.Lorenz
import OAI.NumberTheory.Langlands.LMS.ArithSetup.ArithDegrees
import OAI.NumberTheory.Langlands.EN.AugCost

/-!
# The conclusions of realization:En:min (except extension)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ArithSetup

open Geometry.Langlands Probability.Langlands

open EN _root_.MeasureTheory Set _root_.Filter Topology

/-- q ≺ r, as increasing lists. -/
structure Precedes (q r : ℝ → ℝ) : Prop where
  mono_left : MonotoneOn q (Ioo 0 1)
  mono_right : MonotoneOn r (Ioo 0 1)
  integrable_left : IntegrableOn q (Ioo 0 1)
  integrable_right : IntegrableOn r (Ioo 0 1)
  mean : Cap.tail q 0 = Cap.tail r 0
  tail : ∀ a ∈ Ioo 0 1, Cap.tail q a ≤ Cap.tail r a

variable {C : Ac} [Tensor C] [Rows C] {V : Type} (D : ArithSetup C V)

/-- Choice of RHS formulas in the comparison.
Here z = primed in MS, w = unprimed. -/
structure Ballot where
  Q (A : Row C) (p : RefSite V) (z w : D.system p A) : ℝ → ℝ
  d (A : Row C) (p : RefSite V) (z w : D.system p A) : ℝ

structure OptimumAt (b : D.Ballot) (A : Row C) (S : RefSpec V) : Prop where
  sharp (z : D.Refs S A) : IsHN (D.cost S z) (D.minimizer S z)
  min (z : D.Refs S A) (x : D.G A) : D.obj S z (D.minimizer S z) ≤ D.obj S z x
  unique (z : D.Refs S A) (x : D.G A) :
    D.obj S z x ≤ D.obj S z (D.minimizer S z) → x = D.minimizer S z
  mean (z : D.Refs S A) : rk (D.minimizer S z) = ∑ i, S.w i * rk (z i)
  continuous : Continuous (D.minimizer S : D.Refs S A → _)
  increasing : Monotone (D.minimizer S : D.Refs S A → _)
  tensor {B} (h : D.Neutral B) (z : D.Refs S A) (w : D.Refs S B) :
    D.minimizer S (D.mul S z w) = D.G.mul (D.minimizer S z) (D.minimizer S w)
  majorize (z w : D.Refs S A) :
    Precedes (Cap.q (D.minimizer S z) (D.minimizer S w))
      (fun t => ∑ i, S.w i * b.Q A _ (z i) (w i) t)
  shorter (z w : D.Refs S A) :
    dist (D.minimizer S z) (D.minimizer S w) ≤ ∑ i, S.w i * b.d A _ (z i) (w i)

structure Optimal (b : D.Ballot) : Prop where
  tensor_neutral {A B} : D.Neutral A → D.Neutral B → D.Neutral (A * B)
  generic {A} (x y : D.G A) : (D.sunMap A .gen).J x y = pairing x y
  payment {A} (i : V) (x : D.G A) (y : D.L i A) :
    Tendsto (fun t => (t^2 * dist x 0 ^ 2 - dist (D.sun i (dilate t x)) y ^ 2)/(2*t))
      atTop (𝓝 ((D.sunMap A (.loc i)).J x y))
  optimum {A} : D.Neutral A → ∀ {S}, S.Valid D.wt → D.OptimumAt b A S

variable {D} {b : D.Ballot}

theorem StrongTheory.sorted (h : D.StrongTheory) : D.Sorted where
  toTheory := h.toTheory
  submod {A} ha {S} hs z x y := by
    have := h.cone
    have k : IsHN (D.cost S z) (D.minimizer S z) :=
      (h.goodHeight ha).isHN_aug hs z
    have hn u : D.cost S z u ≠ ⊥ :=
      ne_of_gt ((EReal.bot_lt_coe _).trans_le (k.support u))
    rw [← EReal.neg_le_neg_iff, EReal.neg_add, EReal.neg_add]
    · exact (h.degrees ha).supermod hs z x y
    all_goals first | exact .inl (hn _) | exact .inr (hn _)

theorem Sorted.optimal [JTheory.{0}] (h : D.Sorted)
    (hb : ∀ A p z w, Cap.Vote (D.sunAt p) z w (b.Q A p z w) (b.d A p z w)) :
    D.Optimal b := by
  have := h.cone
  refine ⟨h.neutral_mul, fun x y => D.J_gen_eq x y,
    fun i x y => ?_, fun {A} ha {S} hs => ?_⟩
  · rw [D.sunMap_J_eq]
    exact (D.sun i).laws.J_seq ..
  refine ⟨h.isHN ha hs, fun z => (h.isHN ha hs z).min, fun z _ => (h.isHN ha hs z).unique,
    h.rk_minimizer ha hs, h.continuity ha hs, h.monotone ha hs, h.tensor ha hs, ?_, ?_⟩
  · intro z w
    let q i := b.Q A _ (z i) (w i)
    have hv i := hb A _ (z i) (w i)
    change Precedes _ (fun t => ∑ i, S.w i * q i t)
    have eq {a} (ha : 0 ≤ a) : Cap.tail (fun t => ∑ i, S.w i * q i t) a =
        ∑ i, S.w i * Cap.tail (q i) a := by
      rw [Cap.tail, integral_finsetSum]
      · simp only [Cap.tail, integral_const_mul]
      · exact fun i _ => ((hv i).integrable.mono_set
          (Ioo_subset_Ioo ha le_rfl)).const_mul _
    refine ⟨Cap.q_mono .., fun s hs' t ht hst => Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((hv i).mono hs' ht hst) (hs.nonneg i),
      (Cap.q_int ..).integrableOn,
      integrable_finsetSum _ (fun i _ => (hv i).integrable.const_mul _), ?_, ?_⟩
    · rw [eq le_rfl, Cap.q_mean, h.rk_minimizer ha hs, h.rk_minimizer ha hs]
      simp only [q, (hv _).mean, mul_sub, Finset.sum_sub_distrib]
    · intro a ha'
      rw [eq ha'.1.le, Cap.q_tail _ _ ha']
      have hain : 1-a ∈ Ioo 0 1 := ⟨sub_pos.mpr ha'.2, sub_lt_self _ ha'.1⟩
      refine h.tail_le ha hs z w hain ?_ (fun i _ _ _ => (hv i).band ha')
      intro t
      rw [← callPayoff_displacement, mul_comm t]
      exact lorenz_le_call (integrable_displacement ..)
        (by simpa using Ioo_subset_Icc_self hain) t
  · intro z w
    exact h.dist_le ha hs z w (fun i => (hb ..).nonneg) (fun i => (hb ..).quad)

end OAI.NumberTheory.Langlands.LMS.ArithSetup
