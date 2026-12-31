module

public import OAI.NumberTheory.Langlands.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid

import OAI.NumberTheory.Langlands.LatticeModifications.Brake

/-!
# Exact vs nominal mass
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Real _root_.Topology

lemma Micro.trunc_le_lg (m : Micro) : (m.trunc : ℝ) ≤ m.lg := by
  have h := log_pos m.lg_gt
  unfold Micro.trunc
  rw [Nat.cast_add,Nat.cast_one]
  by_cases hh : 0 ≤ log (log m.lg)
  · linarith [log_le_sub_one_of_pos m.lg_pos,
      log_le_sub_one_of_pos h, Nat.floor_le hh]
  · rw [Nat.floor_of_nonpos (le_of_not_ge hh),Nat.cast_zero,zero_add]
    exact m.lg_gt.le

lemma Micro.card_leaf_le (m : Micro) : (Fintype.card m.Leaf : ℝ) ≤ 3*m.lg := by
  rw [card_leaf,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  linarith [m.trunc_le_lg,m.lg_gt]


lemma lot_bound (c : ℝ) :
    ∀ᶠ m in comap Micro.M atTop, ∀ (t : TrimBits) (s : ℝ), |s| ≤ c →
      1 - 3/m.M ≤ t.lot m s / t.quota m s := by
  filter_upwards [Micro.mills c] with m hm t s hs
  have hlg : m.lg ≤ m.nu := le_self_pow₀ m.lg_gt.le (by decide)
  have hp : m.peak⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le ((one_lt_exp_iff.mpr zero_lt_one).trans m.gt).le
      (m.lg_gt.le.trans hlg))
  have hq : (1 + -(m.peak⁻¹))^(t.leaves m).card ≤ t.lot m s / t.quota m s := by
    rw [t.quota_eq, TrimBits.lot, ← Finset.prod_div_distrib, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by linarith) fun l _ => ?_
    have hl : |m.fee s l| ≤ c := by
      cases l
      · exact hs
      · simpa [Micro.fee] using (abs_nonneg s).trans hs
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [neg_le_of_abs_le (hm _ hl)]
  apply le_trans _ ((one_add_mul_le_pow (by linarith) _).trans hq)
  have h : ((t.leaves m).card : ℝ)*m.peak⁻¹ ≤ 3/m.M := by
    rw [← div_eq_mul_inv,Micro.peak,mul_comm, div_mul_eq_div_div]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    apply (Nat.cast_le.mpr (Finset.card_le_univ _)).trans
    exact m.card_leaf_le.trans (by gcongr)
  linarith

variable {I : Type*} {U : UFrame I}

lemma BigMicro.lot {m : I → Micro} (hm : BigMicro U m)
    {s : I → ℝ} {c : ℝ} (hs : ∀ᶠ i in U.f, |s i| ≤ c) (t : I → TrimBits) :
    Tendsto (fun i => (t i).lot (m i) (s i) / (t i).quota (m i) (s i)) U.f (𝓝 1) := by
  have h : Tendsto m U.f (comap Micro.M atTop) := tendsto_comap_iff.mpr hm
  have h1 : Tendsto (fun i => 1 - 3/(m i).M) U.f (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (3:ℝ))).div_atTop hm)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
  · filter_upwards [h.eventually (lot_bound c), hs] with i h' hs'
    exact h' _ _ hs'
  · exact Eventually.of_forall fun i => (div_le_one (TrimBits.quota_pos ..)).mpr
      (TrimBits.lot_le ..)

namespace Station

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {r : Station I l y} {A : Badges}

lemma Valid.lot (hr : r.Valid U A) (P : Reserve) :
    Tendsto (fun i => r.lot P A i / r.quota P A i) U.f (𝓝 1) := by
  simp only [Station.lot, Station.quota, ← Finset.prod_div_distrib]
  have one : ∏ _b : A, (1:ℝ) = 1 := by simp
  rw [← one]
  refine tendsto_finsetProd _ fun b _ =>
    (hr.flight.big b b.2).lot (c := |r.s0.score b| + 1) ?_ (fun _ => P.bits b)
  exact (hr.s.score b b.2).abs.eventually
    (ge_mem_nhds (lt_add_one |r.s0.score b|))


variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    {D : ∀ i, Vox R p (C i)}

lemma Valid.capsule_valid (hr : r.Valid U A) (hD : ∀ i, (D i).RankLaw)
    (q : Gears) (P : Reserve) : (r.capsule D q P A).Valid U where
  mass_le := (hr.mass_le q).imp fun _ h => h.mono fun _ hx => hx P
  cut_le := by
    refine ⟨1, Eventually.of_forall fun i X => ?_⟩
    rw [one_mul]
    exact (r.cut_le P A i (hD i) X).trans <| (r.lot_le ..).trans_eq (r.quota_eq ..)

end Station

end OAI.NumberTheory.Langlands.LatticeModifications
