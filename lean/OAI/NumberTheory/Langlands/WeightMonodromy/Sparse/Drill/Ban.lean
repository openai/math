module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill.Descent

import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request.PrimeDot
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MeshBasic
import OAI.NumberTheory.Langlands.FinPlace.Place

/-!
# Banning primes

We use as permitted edges the pairs with at least one overlap
away from the ban set. The total weight of all remaining edges
is bounded in terms of the log-harmonic sum over banned primes.

For one place and high vertex, at most one low vertex can receive
a nonzero contribution, by labels. The cost of the intersection
for such an overlap is at most 2 times the span of the high cell,
and this gives an upper bound proportional to high mass times
low order times n·log(p)/p.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill

open Real GField Restr Incidence

variable (d : Drill)

/-- A permitted edge. -/
@[expose] def Permit (g) (ban : Finset Nat.Primes)
    (i : (d.low g).Vert) (j : d.high.Vert) : Prop :=
  ∃ v : d.r.V, v.val.p ∉ ban ∧ d.R.Overlap (d.low g) d.high i j v

/-- Budget for lost edge weights. -/
@[expose] def loss (ban : Finset Nat.Primes) : ℝ :=
  d.H * (2 * lowOrder d.K₀) * ∑ p ∈ ban, logPrime p / p.val

theorem fee_eq (ban) :
    fee d.T d.H d.K₀ ban = d.H / d.T + 5000 * d.loss ban := by
  rw [fee, loss]; ring

private theorem log_discount (p : Nat.Primes) : 0 ≤ logPrime p / p.val :=
  div_nonneg (log_nonneg (by exact_mod_cast p.property.one_lt.le)) (by positivity)

variable {d} (hd : d.Valid)

namespace Valid

include hd

theorem loss_nonneg (ban) : 0 ≤ d.loss ban :=
  mul_nonneg (mul_nonneg hd.H0
    (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_lowOrder _))))
    (Finset.sum_nonneg (fun _ _ => log_discount _))

open FinPlace in
private theorem frob (v : d.r.V) (hp : v.val.p ∉ d.bad) :
    res d.h ((d.r.place v).arFrob ℚ) = ((d.r.place v).below d.h).arFrob ℚ := by
  have hu : (d.r.place v).inertia ℚ = ⊥ :=
    (unram_iff_inertia (by apply p_injective; simp [Request.place, p_restrict])).mp (hd.setup.unram _ hp)
  have hf := ((d.r.place v).isFrobPow_arFrob 1).res d.h
  rwa [zpow_one, IsFrobPow, zpow_one, row_eq, ← map_res_inertia, hu, Subgroup.map_bot,
    Subgroup.mem_bot, mul_inv_eq_one] at hf

variable {g : d.K₀.G} {i : (d.low g).Vert} {j : d.high.Vert} {ban : Finset Nat.Primes}

theorem link {k} (hp : d.Permit g ban i (d.proj k)) :
    Link d.bad ban d.h d.Q (d.lowEquiv g i) k := by
  obtain ⟨v, hb, h⟩ := hp
  have he : ((d.r.place v).below d.h).p = v.val.p :=
    ((d.r.place v).p_below _).trans (FinPlace.p_restrict ..)
  have hn : v.val.p ∉ d.bad := h.active.1
  refine ⟨(d.r.place v).below d.h, he.symm ▸ hn, he.symm ▸ hb, ?_, ?_, ?_⟩
  · have ht : 0 < (d.Q.cell k.1).hi + logPrime v.val.p := h.hit.lt
    rw [he]
    linarith only [ht, (hd.good.partition.le k.1).2]
  · have ht : (d.Q.cell k.1).lo + logPrime v.val.p < 1 / 16 := h.hit.symm.lt
    rw [he]
    linarith only [ht, (hd.good.partition.le k.1).1]
  · rw [← hd.frob v hn]
    exact h.label.symm

theorem permit_link {κ : Type} {tag : d.Q.Vert → κ} {q}
    (hq : tag = q ∘ d.proj) (hp : d.Permit g ban i j) :
    ∃ k, tag k = q j ∧ Link d.bad ban d.h d.Q (d.lowEquiv g i) k := by
  obtain ⟨k, rfl⟩ := d.proj_surjective j
  exact ⟨k, congrFun hq _, hd.link hp⟩

private theorem factor_le (g) : d.R.factor (d.low g).toSide d.high.toSide ≤ 1 := by
  rw [Route.factor]
  apply le_trans (mul_le_of_le_one_right (exp_pos _).le ?_)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))
  change 1 - (basin d.h₀ g).lowOrd 1 / d.high.highOrd d.H ≤ _
  rw [lowOrd_basin]
  exact sub_le_self _ (div_nonneg (zero_le_one.trans (one_le_lowOrder _))
    (zero_le_one.trans hd.high_fits.ord_min))

private theorem highMass_nonneg (j : d.high.Vert) : 0 ≤ d.high.highMass d.H j :=
  div_nonneg (mul_nonneg hd.H0 (div_nonneg (hd.high_good.partition.pos j.1).span_pos.le
    hd.high_good.pos.span_pos.le)) (by positivity)

variable {v : d.r.V}

omit hd in
private theorem cost_inter (h : d.R.Overlap (d.low g) d.high i j v) :
    let J := ((d.low g).seg i).inter ((d.high.seg j).shift (d.R.logP v))
    0 ≤ J.cost ∧ J.cost ≤ 2 * (d.high.seg j).span := by
  intro J
  have hp : J.Pos := by
    obtain ⟨x, h₁, h₂⟩ := h.hit
    exact Seg.pos_of_mem (x := x) ⟨max_le h₁.1 h₂.1, lt_min h₁.2 h₂.2⟩
  have hhi : exp J.hi ≤ 2 := (exp_le_exp.mpr (min_le_left ..)).trans exp_sixteenth
  have hs : J.span ≤ (d.high.seg j).span := by
    rw [← (d.high.seg j).span_shift (d.R.logP v)]
    exact Seg.span_mono ⟨le_max_right .., min_le_right ..⟩
  exact ⟨hp.cost_pos.le, hp.cost_upper.le.trans (mul_le_mul hhi hs hp.span_pos.le
    (by norm_num))⟩

private theorem portion_le (h : d.R.Overlap (d.low g) d.high i j v) :
    d.R.overlapPortion (d.low g) d.high i j v ≤
      d.high.highMass d.H j * (2 * lowOrder d.K₀) *
        (d.W.n v * (logPrime v.val.p / v.val.p.val)) := by
  rw [Route.overlapPortion]
  rw [ite_eq_left h, Route.lowShare]
  have he : d.R.logP v * exp (-d.R.logP v) = logPrime v.val.p / v.val.p.val := by
    change logPrime _ * exp (- logPrime _) = _
    rw [exp_neg, logPrime, exp_log (by exact_mod_cast v.val.p.property.pos), div_eq_mul_inv]
  rw [he]
  have hv : d.R.vol = d.H := scale_vol ..
  have hn : d.R.n v = d.W.n v := rfl
  rw [hv, hn]
  have hc := cost_inter h
  have hc0 := hc.1
  have hc1 := hc.2
  have : 0 ≤ d.H := hd.H0
  have : 0 ≤ d.W.n v := (d.r.n_pos v).le
  have : 0 ≤ d.high.horiz := mul_nonneg hd.high_good.pos.span_pos.le (div_nonneg
    (by positivity) (by positivity))
  have : 0 ≤ (d.low g).I.cost := (good_basin d.h₀ g).pos.cost_pos.le
  have := log_discount v.val.p
  let L (x f : ℝ) :=
    d.H * (x / (d.low g).I.cost) / (d.low g).S.card *
      (f / d.high.horiz * (logPrime v.val.p / v.val.p.val) * d.W.n v)
  calc
    _ ≤ L (((d.low g).seg i).inter ((d.high.seg j).shift (d.R.logP v))).cost 1 := by
      unfold L
      gcongr
      exact hd.factor_le _
    _ ≤ L (2 * (d.high.seg j).span) 1 := by
      unfold L
      gcongr
    _ = _ := by
      rw [← show (d.low g).lowOrd 1 = lowOrder d.K₀ from lowOrd_basin d.h₀ g]
      unfold L
      simp only [Meshed.highMass, Side.lowOrd, Side.vert, Side.horiz, Side.density,
        div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring

open Classical

variable (g ban v)

private theorem portion_lost (j : d.high.Vert) :
    ∑ i with ¬ d.Permit g ban i j, d.R.overlapPortion (d.low g) d.high i j v ≤
      d.high.highMass d.H j * (2 * lowOrder d.K₀) *
        (d.W.n v * (if v.val.p ∈ ban then logPrime v.val.p / v.val.p.val else 0)) := by
  let I := Finset.univ.filter (fun i => ¬ d.Permit g ban i j)
  by_cases hex : ∃ i ∈ I, d.R.Overlap (d.low g) d.high i j v
  · obtain ⟨i, hi, hov⟩ := hex
    have hp : v.val.p ∈ ban := by
      by_contra hp
      exact (Finset.mem_filter.mp hi).2 ⟨v, hp, hov⟩
    rw [ite_eq_left hp, Finset.sum_eq_single_of_mem i hi]
    · exact hd.portion_le hov
    · intro k _ hne
      have hk : ¬ d.R.Overlap (d.low g) d.high k j v := fun h =>
        hne (Prod.ext rfl (Subtype.ext ((d.R.frob v).injective
          (h.label.trans hov.label.symm))))
      rw [Route.overlapPortion, ite_eq_right hk]
  · rw [Finset.sum_eq_zero]
    · exact mul_nonneg (mul_nonneg (hd.highMass_nonneg j)
        (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_lowOrder _))))
        (mul_nonneg (d.r.n_pos v).le (ite_nonneg (log_discount _) le_rfl))
    · intro i hi
      rw [Route.overlapPortion, ite_eq_right (fun h => hex ⟨i, hi, h⟩)]

theorem lost :
    ∑ k : (d.low g).Vert × d.high.Vert with ¬ d.Permit g ban k.1 k.2,
      d.R.overlapWeight (d.low g) d.high k.1 k.2 ≤ d.loss ban := by
  let f (p : Nat.Primes) := if p ∈ ban then logPrime p / p.val else 0
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ ≤ ∑ j, d.high.highMass d.H j * (2 * lowOrder d.K₀) *
        (∑ v : d.r.V, d.W.n v * f v.val.p) := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      dsimp only
      rw [← Finset.sum_filter]
      unfold Route.overlapWeight
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => hd.portion_lost g ban v j
    _ ≤ d.loss ban := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hd.high_good.sum_highMass]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hd.H0
        (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_lowOrder _))))
      refine (d.r.dot_primes f).trans_le ?_
      unfold f
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun _ _ _ => log_discount _)

end Valid

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill
