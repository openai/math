module

public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Engine
public import OAI.NumberTheory.Langlands.LMS.Signals
import OAI.NumberTheory.Langlands.LMS.TestGeometry
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.FieldSimp

/-! # Pricing the raw signals -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof.Raw

open EN _root_.Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type}

abbrev slot (base : I) : RefSite I → I
  | .gen => base
  | .loc i => i

abbrev heads (L : I → LMS C) (base : I) := fun p => L (slot base p)

variable {n : I → ℝ} {L : I → LMS C} {base : I}

/-- Every signal has a lift in the generic cone with the corresponding price. -/
def Read (q : Signals n L base) (E : Engine n (heads L base)) : Prop :=
  ∀ {A} {x : Trace L A} {c}, q.cap x c →
    ∃ z : E.G A, E.ht.h z ≤ c ∧
      ∀ p t, 0 ≤ t → E.r p (dilate t z) = x (slot base p) t

variable {q : Signals n L base} {A B : Row C} {T : Fleet (heads L base)}

private def Matches (y : T.Token A) (x : Trace L A) : Prop :=
  ∀ p t, 0 ≤ t → (T p).solar (dilate t (y p)) = x (slot base p) t

private def cap (q : Signals n L base) (y : T.Token A) (c : ℝ) : Prop :=
  ∃ x : Trace L A, q.cap x c ∧ Matches y x

private lemma mul {y : T.Token A} {z : T.Token B} {c d} (hy : cap q y c) (hz : cap q z d) :
    cap q (fun p => (T p).space.mul (y p) (z p)) (c+d) := by
  obtain ⟨x, hx, m⟩ := hy
  obtain ⟨w, hw, u⟩ := hz
  refine ⟨_, q.tensor hx hw, fun p t ht => ?_⟩
  rw [← LMS.mul_dilate, Solar.map_mul, m p t ht, u p t ht]

variable {x : Trace L A} {y : T.Token A} {c : ℝ}

private lemma speed (hx : q.cap x c) (i) :
    dist (x i 1) 0 = dist (x base 1) 0 := by
  simpa [q.start hx] using q.speed hx i zero_le_one (le_refl 0)

private lemma norm (match_ : Matches y x) (p) :
    dist (y p) 0 = dist (x (slot base p) 1) 0 := by
  rw [← match_ p 1 zero_le_one, Solar.dist_zero, one_dilate]

private lemma norm_eq (hy : cap q y c) (p) :
    dist (y p) 0 = dist (y .gen) 0 := by
  obtain ⟨x, hx, hm⟩ := hy
  rw [norm hm, norm hm]
  exact speed hx _

variable [JTheory.{0}]

private def query (x : Trace L A) (m : Test A) (i : I) (t : ℝ) : ℝ :=
  (t ^ 2 * dist (x i 1) 0 ^ 2 - dist (x i t) (m.eval (L i)) ^ 2) / (2 * t)

private def wage (y : T.Token A) (m : Test A) (p : RefSite I) :=
  (T p).solar.J (y p) (m.eval (L (slot base p)))

private lemma tendsto_query (hm : Matches y x) (m : Test A) (p) :
    Tendsto (query x m (slot base p)) atTop (𝓝 (wage y m p)) := by
  refine ((T p).solar.laws.J_seq _ _).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [norm hm, hm p t ht]
  rfl

private lemma b_eq (hm : Matches y x) (m : Test A) (p) :
    x.b (slot base p) (m.eval (L (slot base p))) = -wage y m p := by
  unfold Trace.b
  apply Tendsto.limUnder_eq
  refine (tendsto_query hm m p).neg.congr fun t => ?_
  rw [query, ← neg_div, neg_sub, dist_comm _ (m.eval _)]

private lemma gen_pair (hx : q.cap x c) (hm : Matches y x) (m : Test A) :
    pairing (y .gen) (m.eval (T .gen).space) = wage y m .gen := by
  refine tendsto_nhds_unique (unscale ..) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with s hs
  change wage y m .gen = wage y (m.scale s) .gen / s
  refine tendsto_nhds_unique ?_ (((tendsto_query hm (m.scale s) .gen).comp
    (tendsto_id.const_mul_atTop hs)).div_const s)
  refine (tendsto_query hm m .gen).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  change query x m base t = query x (m.scale s) base (s*t) / s
  rw [query, query, q.homogeneous hx m hs.le ht.le]
  field_simp

variable (hn : ∀ i, 0 < n i)
include hn

private lemma budget (hy : cap q y c) : T.Budget n y c := by
  obtain ⟨x, hx, hm⟩ := hy
  have pos (m : Test A) (i) : 0 ≤ n i * T.excess y m i := by
    rw [Fleet.excess, gen_pair hx hm]
    apply mul_nonneg (hn i).le
    apply sub_nonneg.mpr
    refine le_of_tendsto_of_tendsto (tendsto_query hm m .gen)
      (tendsto_query hm m (.loc i)) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    change query x m base t ≤ query x m i t
    rw [query, query, speed hx i]
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (pow_le_pow_left₀ dist_nonneg (q.dominated hx m i ht) 2) _) (by positivity)
  have total (m : Test A) (s : Finset I) : ∑ i ∈ s, n i * T.excess y m i ≤ c := by
    obtain ⟨s', sub, bd⟩ := q.budget hx m s
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun i _ _ => pos m i)).trans (le_trans ?_ bd)
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Fleet.excess, gen_pair hx hm]
    have b := b_eq hm m .gen
    have l := b_eq hm m (.loc i)
    simp only [slot] at b l
    rw [b, l, neg_sub_neg]
    rfl
  refine ⟨total, fun m i => le_trans (neg_nonpos.mpr ?_) (pos m i)⟩
  simpa using total m ∅

private lemma det (hy : cap q y c) (p) :
    (T p).space.Centered (shift (y p) (-rk (y p))) := by
  have scalar (p) : pairing (y p) ((Test.shift (.zero A) 1).eval (T p).space) = rk (y p) := by
    rw [Test.eval, Test.eval, pairing, BTMetric.dist_shift_right_sq,
      BTMetric.dist_shift_left_sq, (T p).space.mass, (T p).space.rk_zero, dist_self]
    ring
  have rank : rk (y p) = rk (y .gen) := by
    cases p with
    | gen => rfl
    | loc i =>
      rw [← scalar, ← scalar]
      exact ((budget hn hy).align _ i (hn i)).symm
  have := (T .gen).pure q.pure
  have star := (T .gen).space.centered_shift (y .gen)
  rw [Centered, LMS.shift_mul_shift, LMS.dist_shift_zero_sq, LMS.dist_shift_zero_sq,
    LMS.rk_mul] at star ⊢
  rw [norm_eq (mul hy hy) p, norm_eq hy p, rank]
  exact star

private def deck (q : Signals n L base) (T : Fleet (heads L base)) (hn : ∀ i, 0 < n i) :
    T.Deck n where
  cap := cap q
  pure := q.pure
  pos := hn
  split m := ⟨_, q.split m, fun p t ht => by
    rw [m.dilate_eval _ ht, Test.path, Solar.map_test]
    rfl⟩
  mul := mul
  budget := budget hn
  det := det hn

lemma exists_read [SyncHull] [HaveMax.{0,0}] [TitsTheory.{0}]
    (q : Signals n L base) :
    ∃ E : Engine n (heads L base), Read q E := by
  obtain ⟨T⟩ := exists_fleet (heads L base)
  obtain ⟨E, ok⟩ := (deck q T hn).run
  refine ⟨E, ?_⟩
  intro A x c hx
  have ray (i) : IsGeoRay (x i) := by
    intro s t hs ht
    rw [q.speed hx i hs ht, q.start hx, speed hx i]
  choose y hy using fun p => to_sky (T p) (q.start hx (slot base p)) (ray _)
  obtain ⟨z, ze, hz⟩ := ok (x := y) ⟨x, hx, hy⟩
  exact ⟨z, ze, fun p t ht => (hz p t).trans (hy p t ht)⟩

end OAI.NumberTheory.Langlands.LMS.ScreenProof.Raw
