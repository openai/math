module

public import OAI.NumberTheory.Langlands.PriceCost
public import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Completeness gives regularity

Also some tools to pass phase bounds to a limit.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open Filter Topology CategoryTheory Limits

variable {C : TriCat.{0}} {ι : Type*} {s : Filter ι} {P : Price C} {x : ι → C} {X : C}

/-- Convergence of numerical measurements. -/
structure Converges (P : Price C) (x : ι → C) (s : Filter ι) (X : C) : Prop where
  mass : Tendsto (fun i => P.mass (x i)) s (𝓝 (P.mass X))
  Z : Tendsto (fun i => P.Z (x i)) s (𝓝 (P.Z X))
  r (p : ℝ) : Tendsto (fun i => P.r p (x i)) s (𝓝 (P.r p X))

lemma converges_direct {f : ∀ i, x i ⟶ X} (t : Tendsto (fun i => P.cost (f i)) s (𝓝 0)) :
    P.Converges x s X where
  mass := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => by rw [dist_comm, Real.dist_eq]; exact P.abs_mass_sub_le_cost (f i)) t)
  Z := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => by rw [dist_comm, dist_eq_norm]; exact P.norm_Z_sub_le_cost (f i)) t)
  r p := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => by rw [dist_comm, Real.dist_eq]; exact P.abs_r_sub_le_cost p (f i)) t)

lemma converges_inverse {f : ∀ i, X ⟶ x i} (t : Tendsto (fun i => P.cost (f i)) s (𝓝 0)) :
    P.Converges x s X where
  mass := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => by rw [Real.dist_eq]; exact P.abs_mass_sub_le_cost (f i)) t)
  Z := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => by rw [dist_eq_norm]; exact P.norm_Z_sub_le_cost (f i)) t)
  r p := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => by rw [Real.dist_eq]; exact P.abs_r_sub_le_cost p (f i)) t)

section

variable [s.NeBot] {p : ℝ}

lemma Converges.low' (t : P.Converges x s X)
    (h : ∀ q > p, ∀ᶠ i in s, P.Low q (x i)) : P.Low p X := by
  rw [P.low_iff_r]
  intro q pq
  obtain ⟨u,a,b⟩ := exists_between pq
  exact tendsto_nhds_unique (t.r q) (tendsto_const_nhds.congr'
    ((h u a).mono (fun _ l => (P.low_iff_r.mp l q b).symm)))

lemma Converges.low (t : P.Converges x s X)
    (h : ∀ᶠ i in s, P.Low p (x i)) : P.Low p X :=
  t.low' (fun _ e => h.mono (fun _ l => P.low_mono l e.le))

lemma Converges.ge (t : P.Converges x s X)
    (h : ∀ᶠ i in s, P.Ge p (x i)) : P.Ge p X :=
  P.ge_iff_r.mpr (fun q qp => tendsto_nhds_unique (t.r q) (tendsto_const_nhds.congr'
    (h.mono (fun _ g => (P.ge_iff_r.mp g q qp).symm))))

end

variable {p : ℝ}

lemma mass_lower_le_cost (P : Price C) {A : C} (a : P.High p A) (f : A ⟶ X) :
    P.mass (P.lower p X) ≤ P.cost f := by
  have k := P.cut p (C.coneObj f)
  obtain ⟨B,t,u⟩ := (C.coneObj_ext f).assoc' k.ext
  have m : P.IsCut p B X _ := ⟨P.high_ext u a k.high, k.low, t⟩
  rw [P.mass_iso m.lower.some]
  exact P.mass_lower_le ..

lemma high_direct [s.NeBot] {f : ∀ i, x i ⟶ X}
    (t : Tendsto (fun i => P.cost (f i)) s (𝓝 0))
    (h : ∀ᶠ i in s, P.High p (x i)) : P.High p X := by
  rw [(P.cut p X).high_iff, ← P.mass_eq_zero_iff]
  exact le_antisymm (ge_of_tendsto t (h.mono (fun i a => P.mass_lower_le_cost a (f i))))
    (P.mass_nonneg _)

lemma summable_of_nonneg_le_diff {a b : ℕ → ℝ}
    (an : ∀ n, 0 ≤ a n) (bn : ∀ n, 0 ≤ b n)
    (h : ∀ n, a n ≤ b n - b (n+1)) : Summable a :=
  summable_of_sum_range_le an (c := b 0) (fun n => (Finset.sum_le_sum (fun i _ => h i)).trans
    (by rw [Finset.sum_range_sub']; exact sub_le_self _ (bn _)))

lemma Complete.regular (h : P.Complete) : P.Regular := by
  intro X p
  obtain ⟨u,anti,gt,t⟩ := exists_seq_strictAnti_tendsto p
  let x n := P.piece p (u n) X
  have high (n) : P.High p (x n) :=
    (P.cut (u n) _).high_B (P.upper_high p X)
  have low (n) : P.Low (u n) (x n) := (P.cut (u n) _).low
  have step (n) : ∃ f : x n ⟶ x (n+1), P.cost f ≤ P.mass (x n) - P.mass (x (n+1)) := by
    have k := P.cut_piece (gt (n+1)).le (anti (Nat.lt_succ_self n)).le X
    obtain ⟨_,f,j⟩ := k.ext
    refine ⟨f, ?_⟩
    unfold x
    rw [P.cost_eq' j, P.mass_split k, add_sub_cancel_right]
  choose f hf using step
  have summit : P.DirectSummit x f :=
    ⟨⟨p, u 0, fun n => ⟨high n, P.low_mono (low n) (anti.antitone (Nat.zero_le n))⟩⟩,
      summable_of_nonneg_le_diff (fun _ => P.cost_nonneg _) (fun n => P.mass_nonneg (x n)) hf⟩
  obtain ⟨Y,g,_,tg⟩ := h.direct summit
  have a := high_direct tg (.of_forall high)
  have conv := converges_direct tg
  have b : P.Low p Y := conv.low' (fun q pq => (t.eventually (gt_mem_nhds pq)).mono
    (fun n hn => P.low_mono (low n) hn.le))
  have z := (IsZero.iff_id_eq_zero Y).mpr (P.orth a b _)
  have m := conv.mass
  rw [P.mass_of_isZero z] at m
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε pos
  obtain ⟨n,hn⟩ := (m.eventually (gt_mem_nhds pos)).exists
  filter_upwards [Ico_mem_nhdsGE (gt n)] with q hq
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (P.monotone_mass_lower X hq.1))]
  refine lt_of_le_of_lt ?_ hn
  rw [show x n = P.piece p (u n) X by rfl, P.mass_piece (gt n).le]
  exact sub_le_sub (P.monotone_mass_lower X hq.2.le) le_rfl

end OAI.NumberTheory.Langlands.Price
