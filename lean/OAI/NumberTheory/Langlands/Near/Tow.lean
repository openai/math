module

public import OAI.NumberTheory.Langlands.Near.Trail
import OAI.NumberTheory.Langlands.Near.Patch

/-!
# Constructing a near-identity frame by averaging
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open Filter Topology

lemma Samples.tiny {X K : Type} [NormedField K] {R : Scalars X K}
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (S : Samples R H) (x : X) {P : H → Prop} (hp : ∀ᶠ k in 𝓝 1, P k) :
    ∃ U : Levels H, ∀ k ∈ U, P k := by
  obtain ⟨W,w,wo,w1⟩ := mem_nhds_iff.mp hp
  obtain ⟨f,m,t,cut⟩ := S.isolate x wo.isClosed_compl.isCompact 1 (by simpa using w1)
  obtain ⟨U,u⟩ := S.smooth m
  refine ⟨U,fun k hk => w ?_⟩
  by_contra h
  have v := DFunLike.congr_fun (u k hk) (x,1)
  simp [t,cut k h] at v

open ArithmeticGeometry.Langlands.FF NearDisc
open scoped Analysis.Langlands.MNA

variable {p n : ℕ} [Fact p.Prime] [Theory] {I : Region} [I.IsBounded]
  {H : Type} [Group H] [TopologicalSpace H]

namespace Trail

open ArithmeticGeometry.Langlands

variable (T : Trail p n H) (u : Bool)

/-- Twisted action on matrix columns. Its fixed points in pool are
precisely the band false → u. -/
def tow (k : H) : Panel p n I H →+ Panel p n I H where
  toFun X := T.pin I u k * drift k X
  map_zero' := by rw [map_zero,mul_zero]
  map_add' _ _ := by rw [map_add,mul_add]

lemma tow_eq (k : H) (X : Panel p n I H) :
    T.tow u k X = T.pin I u k * drift k X := rfl

lemma tow_mul (k l : H) (X : Panel p n I H) :
    T.tow u (k*l) X = T.tow u k (T.tow u l X) := by
  simp only [tow_eq,map_mul,drift_mul,drift_pin,mul_assoc]

lemma tow_scale (k : H) (a : FieldRow p I H) (X : Panel p n I H) :
    T.tow u k (a • X) = deck k a • T.tow u k X := by
  rw [tow_eq, tow_eq, drift_smul, mul_smul_comm]

lemma continuous_tow (k) : Continuous (T.tow (I:=I) u k) :=
  continuous_const.mul (continuous_drift _)

variable {T}

lemma tow_tendsto {X} (h : X ∈ T.pool I) :
    Tendsto (fun k => T.tow u k X) (𝓝 1) (𝓝 X) := by
  have d : Tendsto (fun k => drift k X) (𝓝 1) (𝓝 X) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    obtain ⟨U,v⟩ := tiny_deck (h i j) (half_pos e)
    filter_upwards [U.isOpen.mem_nhds (show (1:H) ∈ U from U.one_mem)] with k hk
    rw [dist_eq_norm, drift_apply]
    exact (v _ hk).trans_lt (half_lt_self e)
  simpa only [tow_eq,map_one,one_mul] using
    ((T.continuous_pin I u).tendsto 1).mul d

variable {u}

lemma tow_pool (u) (k) {X} (h : X ∈ T.pool I) : T.tow u k X ∈ T.pool I :=
  mul_mem (T.pool_pin _ _) (pool_drift _ h)

lemma tow_le (b : ∀ k, ‖T.pin I u k‖ ≤ 1) (k) (X : Panel p n I H) :
    ‖T.tow u k X‖ ≤ ‖X‖ :=
  (small_mul (b k)).trans (drift_le k X)

variable [IsTopologicalGroup H] [CompactSpace H]

lemma tow_uniform (b : ∀ k, ‖T.pin I u k‖ ≤ 1) {X} (h : X ∈ T.pool I)
    {ε : ℝ} (e : 0 < ε) :
    ∃ U : Levels H, ∀ k l, code U k = code U l → ‖T.tow u k X - T.tow u l X‖ ≤ ε := by
  obtain ⟨U,v⟩ := T.S.tiny 0 (Metric.tendsto_nhds.mp (tow_tendsto u h) ε e)
  refine ⟨U, fun k l hk => ?_⟩
  rw [show k = l * (l⁻¹*k) from (mul_inv_cancel_left ..).symm, tow_mul, ← map_sub]
  exact (tow_le b l _).trans
    ((dist_eq_norm ..).symm.trans_le (v _ ((code_one ..).mp (by simp [hk]))).le)
lemma improve (s : Safe I T.S) (b : ∀ k, ‖T.pin I u k‖ ≤ 1)
    {X} (h : X ∈ T.pool I)
    {r ε : ℝ} (hx : ∀ k, ‖T.tow u k X - X‖ ≤ r) (e : 0 < ε) :
    ∃ Y ∈ T.pool I, (∀ k, ‖T.tow u k Y - Y‖ ≤ ε) ∧ ‖Y-X‖ ≤ 2*r := by
  obtain ⟨U,v⟩ := tow_uniform b h (half_pos e)
  obtain ⟨z,m,zb,lv,tr⟩ := s.trace U
  have db (k) := (norm_deck k z).trans_le zb
  let f k := T.tow u k (z • X)
  have gap (k l) (hk : code U k = code U l) : ‖f k - f l‖ ≤ ε := by
    unfold f
    rw [tow_scale,tow_scale,lv.shift hk,← smul_sub]
    exact (norm_smul_le ..).trans
      ((mul_le_mul (db l) (v k l hk) (norm_nonneg _) (by norm_num)).trans_eq
        (mul_div_cancel₀ _ (by norm_num)))
  refine ⟨∑ i, f (rep U i),sum_mem fun _ _ => tow_pool _ _ (pool_smul m h),fun k => ?_,?_⟩
  · rw [map_sum,← Equiv.sum_comp (Equiv.mulLeft (code U k)) (fun i => f (rep U i)),
      ← Finset.sum_sub_distrib]
    refine NA.sum_le e.le fun i _ => ?_
    unfold f
    rw [← tow_mul]
    exact gap _ _ (by simp)
  · have r0 := (norm_nonneg _).trans (hx 1)
    have un : ∑ i, deck (rep U i) z • X = X := by rw [← Finset.sum_smul,tr,one_smul]
    rw [← un,← Finset.sum_sub_distrib]
    refine NA.sum_le (by positivity) fun i _ => ?_
    unfold f
    rw [tow_scale,← smul_sub]
    exact (norm_smul_le ..).trans
      (mul_le_mul (db _) (hx _) (norm_nonneg _) (by norm_num))

lemma fix_tow (s : Safe I T.S) (b : ∀ k, ‖T.pin I u k‖ ≤ 1)
    {X} (h : X ∈ T.pool I)
    {r : ℝ} (hx : ∀ k, ‖T.tow u k X - X‖ ≤ r) :
    ∃ Y, T.Band false u Y ∧ ‖Y-X‖ ≤ 2*r := by
  let P a Z := Z ∈ T.pool I ∧ ∀ k, ‖T.tow u k Z - Z‖ ≤ a
  have closed : IsClosed {w : ℝ × Panel p n I H | P w.1 w.2} :=
    ((T.closed_pool I).preimage continuous_snd).inter (closed_all fun k =>
      isClosed_le (((T.continuous_tow u k).comp continuous_snd).sub continuous_snd).norm
        continuous_fst)
  obtain ⟨Y,⟨m,e⟩,d⟩ := patch_limit (q:=1/2) (C:=2) (by norm_num) (by norm_num)
    ((norm_nonneg _).trans (hx 1)) (by norm_num) P closed (a:=X) ⟨h,hx⟩ (by
      rintro a ap Z ⟨mz,hz⟩
      simpa only [P,and_assoc] using improve s b mz hz (ε := a*(1/2)) (by positivity))
  refine ⟨Y,⟨m,fun k => ?_⟩,d⟩
  rw [pin_false,mul_one]
  simpa [tow_eq,sub_eq_zero] using e k

/-- Near-identity transport to tautological. -/
lemma rope (s : Safe I T.S) {δ : ℝ} (d : δ < 1)
    (h : ∀ k, ‖T.mat k - 1‖ ≤ δ/2) (u : Bool) :
    ∃ Y : Panel p n I H, T.Band false u Y ∧ ‖Y-1‖ ≤ δ := by
  have m (k) := (T.pin_gap I u k).trans (h k)
  have b (k) : ‖T.pin I u k‖ ≤ 1 := by
    simpa using NA.add_le ((m k).trans (by linarith)) (mat_one norm_one.le)
  simpa only [mul_div_cancel₀ δ (by norm_num : (2 : ℝ) ≠ 0)] using
    fix_tow (r:=δ/2) s b (one_mem _) (fun k => by simpa [tow_eq] using m k)

end Trail
end OAI.NumberTheory.Langlands.Near
