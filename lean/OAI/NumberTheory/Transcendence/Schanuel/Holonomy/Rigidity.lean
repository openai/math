module

public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Transport
import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Analytic
import OAI.NumberTheory.Transcendence.Shared.IsPoly
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.PowerSeries.PiTopology

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox

namespace Returns

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p : Pole} {m n : ℕ}

abbrev Mat (n) (ι) := Matrix (Ix n ι) (Ix n ι) ℂ

/-- First-column constraint. -/
def Test (m : ℕ) (T : Mat n ι) : Prop :=
  ∀ w, m < deg w → T w emptyIx = 0

/-- Return at the basepoint. -/
def R (n : ℕ) (g : LoopFamily p ι) :=
  ride n 1 (Site.twist 1 g)

variable (n)

lemma R_one : R n (1 : LoopFamily p ι) = 1 := by simp [R]

lemma R_mul (g h : LoopFamily p ι) : R n (g*h) = R n g * R n h := by
  simp only [R, ride, cmp_twist, map_mul, mul_assoc, inv_mul_cancel_left]

lemma R_switch (g : LoopFamily p ι) :
    R n g = tensorFamily (fun i =>
      switch (hol n (g (i,false)), hol n (g (i,true)))) := by
  rw [R, ride_switch]
  have link (a : Loop p) : hol n (Dot.link 1 (Dot.twist 1 a)) = hol n a := by
    rw [Dot.link, hol_trans, Dot.path_twist, hol_trans, hol_symm, Dot.path_one, hol_refl]
    rw [inv_one, one_mul, mul_one]
  simp only [Pi.one_apply, Site.twist, link]

def duo (g h : ι → Loop p) : LoopFamily p ι
  | (i,false) => g i
  | (i,true) => h i

def L (g : Loop p) := Series.leftMatrix (hol n g).val
def S (g : Loop p) := rightMatrix (hol n g).val

lemma L_one : L n (1 : Loop p) = 1 := by rw [L, FundamentalGroup.one_def, hol_refl]; exact map_one _
lemma S_one : S n (1 : Loop p) = 1 := by
  rw [S, FundamentalGroup.one_def, hol_refl]; exact rightMatrix_one

lemma R_left (g : ι → Loop p) :
    (R n (duo 1 g)).val = piKronecker (fun i => L n (g i)) := by
  simp only [R_switch, tensorFamily_val, switch_val, duo, Pi.one_apply, FundamentalGroup.one_def,
    hol_refl, inv_one, Submonoid.coe_one, rightMatrix_one, mul_one, L]

lemma R_right (g : ι → Loop p) :
    (R n (duo g⁻¹ 1)).val = piKronecker (fun i => S n (g i)) := by
  simp only [R_switch, tensorFamily_val, switch_val, duo, Pi.one_apply, Pi.inv_apply,
    FundamentalGroup.one_def, FundamentalGroup.inv_def, hol_symm, hol_refl, inv_inv,
    Submonoid.coe_one, map_one, one_mul, S]

lemma L_empty (g : Loop p) (w : W n) :
    L n g w emptyW = (hol n g).val.coeff w := by
  simp [L, Series.leftMatrix_apply, emptyW, Series.coeff_eq]

lemma S_empty (g : Loop p) (w : W n) :
    S n g w emptyW = (hol n g).val.coeff w := by
  simp [S, rightMatrix_apply, emptyW, Series.coeff_eq]

lemma base_cmp :
    (cmp n (1 : Site p ι)).val = piKronecker (fun _ => rootMat p n) := by
  simp only [cmp, tensorFamily_val, Pi.one_apply, cmp1, Dot.path_one, hol_refl,
    ← Prod.one_eq_mk, map_one, one_mul, rootGL_val]

lemma L_many (g : ι → Loop p) :
    (piKronecker (fun i => L n (g i))).col emptyIx =
      (cmp n (1 : Site p ι)).val *ᵥ bettiTensor ℂ n g := by
  rw [base_cmp, bettiTensor, piKronecker_mulVec]
  simp_rw [rootMat_bet]
  ext w
  simp only [col_apply, piKronecker_apply, emptyIx, L_empty, piKVec_apply]

omit [DecidableEq ι] in
lemma S_many (g : ι → Loop p) :
    (piKronecker (fun i => S n (g i))).col emptyIx =
      (piKronecker (fun i => L n (g i))).col emptyIx := by
  ext w
  simp only [col_apply, piKronecker_apply, emptyIx, L_empty, S_empty]

lemma span_hol (p : Pole) :
    Submodule.span ℂ (Set.range (fun g : Loop p => (hol n g).val)) = ⊤ := by
  let M := (rootGL p n).val
  let e : Words ℂ n ≃ₗ[ℂ] _ := Series.coeffEquivₗ ℂ
  let A := ((M.toLinearEquiv' (rootGL p n).invertible).trans e.symm).toLinearMap
  have he : (fun g : Loop p => (hol n g).val) =
      A ∘ (fun g => (bet p ℂ n g).coeff) :=
    funext fun g => (e.symm_apply_apply _).symm.trans (congrArg e.symm (rootMat_bet p n g).symm)
  rw [he, Set.range_comp, ← Submodule.map_span, span_bet, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (LinearEquiv.surjective _)

variable {n}
open TPower

lemma column_slot {T : Mat n ι}
    (h : ∀ g : LoopFamily p ι, Commute (R n g).val T) (i : ι) (F : Words ℂ n) :
    slot i (Series.leftMatrix F) *ᵥ T.col emptyIx = slot i (rightMatrix F) *ᵥ T.col emptyIx := by
  have k (g : ι → Loop p) :
      piKronecker (fun j => L n (g j)) *ᵥ T.col emptyIx =
        piKronecker (fun j => S n (g j)) *ᵥ T.col emptyIx := by
    rw [← R_left, ← R_right]
    change (_ * T).col _ = (_ * T).col _
    rw [(h _).eq, (h _).eq, R_left, R_right]
    exact congrArg (T.mulVec) (S_many n g).symm
  have hf : F ∈ Submodule.span ℂ (Set.range (fun g : Loop p => (hol n g).val)) := by
    rw [span_hol]
    trivial
  induction hf using Submodule.span_induction with
  | mem _ hg =>
    obtain ⟨l,rfl⟩ := hg
    change slot i (L n l) *ᵥ _ = slot i (S n l) *ᵥ _
    have u (D : Loop p → Matrix (W n) (W n) ℂ) (hd : D 1 = 1) :
        slot i (D l) = piKronecker (fun j => D ((Pi.mulSingle i l : ι → Loop p) j)) := by
      rw [slot_apply]
      congr 1
      funext j
      by_cases hj : j = i
      · rw [hj, Function.update_self, Pi.mulSingle_eq_same]
      · rw [Function.update_of_ne hj, Pi.mulSingle_eq_of_ne hj, hd]
    rw [u _ (L_one n), u _ (S_one n)]
    exact k _
  | zero => simp only [map_zero]
  | add _ _ _ _ x y => rw [map_add, map_add, add_mulVec, x, y, map_add, map_add, add_mulVec]
  | smul _ _ _ x => rw [map_smul, map_smul, smul_mulVec, x, map_smul, map_smul, smul_mulVec]

lemma column_small {T : Mat n ι}
    (h : ∀ g : LoopFamily p ι, Commute (R n g).val T)
    (w : Ix n ι) (hne : w ≠ emptyIx) (hw : deg w < n) :
    T w emptyIx = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ emptyW := by
    by_contra! hh; exact hne (funext hh)
  have wi : len (w i) < n := lt_of_le_of_lt
    (Finset.single_le_sum (f := fun j => len (w j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hw
  have nil : (w i).val ≠ [] := fun q => hi (BWord.ext q)
  obtain ⟨b,l,e⟩ := List.exists_cons_of_ne_nil nil
  obtain ⟨a,ha⟩ := exists_ne b
  let u : W n := ⟨(w i).val ++ [a], by simpa [len] using wi⟩
  have q := congrFun (column_slot h i (Series.X a)) (Function.update w i u)
  simp only [slot_mulVec, Function.update_self, left_X, right_X,
    Function.update_idem, u, col_apply, ite_mul, zero_mul, one_mul] at q
  have miss (v : W n) : a :: v.val ≠ (w i).val ++ [a] := by rw [e]; simp [ha]
  simpa [miss, ← BWord.ext_iff] using q.symm

lemma scalar_of_commute {T : Mat n ι} (hn : m < n)
    (h : ∀ g : LoopFamily p ι, Commute (R n g).val T)
    (ht : Test m T) :
    ∃ a : ℂ, T = a • 1 := by
  let A : Mat n ι := T emptyIx emptyIx • 1
  refine ⟨_, show T = A from ?_⟩
  have col : T.col emptyIx = A.col emptyIx := by
    ext w
    simp only [A, col_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs with hw
    · rw [hw, smul_eq_mul, mul_one]
    rw [smul_zero]
    rcases lt_or_ge m (deg w) with hdeg | hdeg
    · exact ht _ hdeg
    · exact column_small h _ hw (hdeg.trans_lt hn)
  apply (cmp n (1 : Site p ι)).isUnit.mul_left_inj.mp
  apply bettiTensor_test p
  intro g
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← L_many, ← R_left]
  let B := (R n (duo 1 g)).val
  change (T * B).col emptyIx = (A * B).col emptyIx
  have Bt : Commute B T := h _
  have AB : Commute A B := (Commute.one_left _).smul_left _
  rw [← Bt.eq, AB.eq]
  exact congrArg B.mulVec col

open ConjAct

lemma trace_diff (M : GL (Ix n ι) ℂ) (T : Mat n ι) :
    Matrix.trace (toConjAct M • T - T) = 0 := by
  rw [trace_sub, ConjAct.units_smul_def, trace_units_conj, sub_self]

lemma shift_diff (M : GL (Ix n ι) ℂ) (hm : GradedScaling deg 1 M.val) {k} {T : Mat n ι}
    (ht : ShiftGE (fun i => deg i) (fun i => deg i) (k-1) T) :
    ShiftGE (fun i => deg i) (fun i => deg i) k (toConjAct M • T - T) := by
  have hM := (GradedScaling.iff_triDeg.mp hm).sub_one
  have h1 := hM.mul ht
  have h2 := ht.mul hM
  rw [show 1 + (k-1) = k by omega] at h1
  rw [sub_add_cancel] at h2
  have h := (h1.sub h2).mul_zero hm.ge.inv
  rw [sub_mul _ _ T, one_mul, mul_sub, mul_one, sub_sub_sub_cancel_right, sub_mul, mul_assoc T,
    Units.mul_inv, mul_one] at h
  exact h

lemma commute_diff (M : GL (Ix n ι) ℂ) (T : Mat n ι)
    (h : ∃ a : ℂ, toConjAct M • T - T = a • 1) :
    Commute M.val T := by
  have : Nonempty (Ix n ι) := ⟨emptyIx⟩
  obtain ⟨a,ha⟩ := h
  have tr := trace_diff M T
  rw [ha, trace_smul, trace_one, smul_eq_mul] at tr
  rw [(mul_eq_zero.mp tr).resolve_right (by exact_mod_cast Fintype.card_ne_zero), zero_smul, sub_eq_zero] at ha
  exact (Units.mul_inv_eq_iff_eq_mul M).mp ha

lemma scalar_of_returns (hn : m < n) (T : Mat n ι)
    (h : ∀ g : LoopFamily p ι, Test m (toConjAct (R n g) • T)) :
    ∃ a : ℂ, T = a • 1 := by
  obtain ⟨b,hb⟩ := (Set.finite_range (deg : Ix n ι → ℕ)).bddAbove
  have bd (w : Ix n ι) : deg w ≤ b := hb (Set.mem_range_self w)
  suffices k : ∀ k : ℤ, k ≤ b+1 → ShiftGE (fun w => deg w) (fun w => deg w) k T →
      ∃ a : ℂ, T = a • 1 by
    apply k (-b) (by omega)
    intro w v hw
    have := bd v
    dsimp at hw
    omega
  intro k hk
  induction k, hk using Int.leInductionDown generalizing T with
  | base =>
    intro sh
    refine ⟨0, ?_⟩
    rw [zero_smul]
    exact Matrix.ext fun w _ => sh (by have := bd w; dsimp; omega)
  | pred k _ ih =>
    intro sh
    have test := h 1
    rw [R_one, map_one, one_smul] at test
    apply scalar_of_commute (p := p) hn _ test
    intro g
    apply commute_diff
    refine ih _ ?_ (shift_diff (R n g) (gradedScaling_ride n 1 _) sh)
    intro j
    rw [smul_sub, ← mul_smul, ← map_mul, ← R_mul]
    intro w hw
    rw [Matrix.sub_apply, h _ w hw, h _ w hw, sub_self]

/-- Scalar test by all analytic transport. -/
lemma scalar_of_tests (hn : m < n) (t : Site p ι) (T : Mat n ι)
    (h : ∀ u, Test m ((ride n t u).val * T * ((ride n t u)⁻¹).val)) :
    ∃ a : ℂ, T = a • 1 := by
  have k : ∃ a : ℂ, toConjAct (ride n t 1) • T = a • 1 := by
    apply scalar_of_returns (p := p) hn
    intro g
    rw [← mul_smul, ← map_mul, R, ride_mul]
    exact h _
  obtain ⟨a,ha⟩ := k
  refine ⟨a, MulAction.injective (toConjAct (ride n t 1)) ?_⟩
  dsimp only
  rw [ha, units_smul_def]
  simp

end Returns

namespace Detect

open PowerSeries Filter Topology Metric
variable {ι K : Type} [Fintype ι] [Field K] (φ : K →+* ℂ)
variable {p : Pole}

/-! ## Continuation from subfield directions -/

lemma local_zero {x : ι → ℂ} {f : (ι → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f x)
    (h : ∀ c : ι → K, taylorSeries 0 (fun s => f (x + s • (φ ∘ c))) = 0) :
    f =ᶠ[𝓝 x] 0 := by
  obtain ⟨p,r,hp⟩ := hf
  have line (d : ι → ℂ) (n) :
      coeff n (taylorSeries 0 (fun s => f (x + s • d))) = p n (fun _ => d) := by
    refine coeff_taylorSeries_of_eventually_hasSum (a := fun n => p n (fun _ => d)) ?_ n
    have t : Tendsto (fun s : ℂ => s • d) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun s : ℂ => s • d) by fun_prop).tendsto 0
    filter_upwards [t.eventually hp.eventually_hasSum] with s hs
    refine hs.congr_fun (fun i => ?_)
    rw [(p i).map_smul_univ]
    simp [mul_comm]
  have : CharZero K := φ.charZero
  have van (n) (d : ι → ℂ) : p n (fun _ => d) = 0 := by
    have poly : IsPoly ℂ (fun d => p n (fun _ => d)) := by fun_prop
    obtain ⟨P,hP⟩ := IsPoly.mvPolynomial_iff.mp poly
    have : P = 0 := by
      apply MvPolynomial.funext_set (fun _ => Set.range φ) (fun _ : ι => Set.infinite_range_of_injective φ.injective)
      intro v hv
      choose c hc using show ∀ i, ∃ a, φ a = v i from fun i => hv i (Set.mem_univ i)
      rw [← show φ ∘ c = v from funext hc, hP, ← line, h]
      simp
    rw [← hP, this, map_zero]
  have t : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa using! ((continuous_id.sub continuous_const).tendsto x : Tendsto (fun y => y-x) _ _)
  filter_upwards [t.eventually hp.eventually_hasSum] with y hy
  rw [add_sub_cancel] at hy
  exact hy.unique (by simp [van])

lemma continued (t : Site p ι) {f : Site p ι → ℂ}
    (hf : ∀ u : Site p ι, AnalyticAt ℂ (f ∘ u.go) u.z)
    (h : ∀ c : Coord ι → K, taylorSeries 0 (fun s => f (t.ray (φ ∘ c) s)) = 0)
    (u) : f u = 0 := by
  let P v := f =ᶠ[𝓝 v] 0
  have chart (v : Site p ι) :
      ∀ᶠ a in 𝓝 v, P a ↔ (f ∘ v.go) =ᶠ[𝓝 a.z] 0 := by
    filter_upwards [v.go_z_near.eventually_nhds] with a ha
    rw [← a.map_z, EventuallyEq, eventually_map]
    exact eventually_congr (ha.mono fun b hb => by simp [hb])
  have lc : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro v
    obtain ⟨r,hr,an⟩ := eventually_nhds_iff_ball.mp (hf v).eventually_analyticAt
    let B := ball v.z r
    have ab : AnalyticOnNhd ℂ (f ∘ v.go) B := an
    have key : ∀ᶠ a in 𝓝 v, P a ↔ B.EqOn (f ∘ v.go) 0 := by
      filter_upwards [chart v, Site.continuous_z.continuousAt (ball_mem_nhds _ hr)] with a ha hb
      exact ha.trans ⟨ab.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball ..).isPreconnected hb, fun e => e.eventuallyEq_of_mem (isOpen_ball.mem_nhds hb)⟩
    exact key.mono fun _ ha => propext (ha.trans key.self_of_nhds.symm)
  suffices P u from this.self_of_nhds
  rw [lc.apply_eq_of_preconnectedSpace u t]
  exact (chart t).self_of_nhds.mpr (local_zero φ (hf t) h)

open Flags Returns
open scoped Matrix.Norms.Operator
variable [DecidableEq ι] (t : Site p ι) {m n : ℕ}

def Good (m : ℕ) (T : Matrix (Ix n ι) (Ix n ι) ℂ⟦X⟧) : Prop :=
  ∀ (c : Coord ι → K) w, m < deg w →
    ((drive p n t.z (φ ∘ c)).val * T * (drive p n t.z (φ ∘ c))⁻¹.val) w emptyIx = 0

lemma scalar_const (hn : m < n) (M : Mat n ι)
    (h : Good φ t m (M.map C)) : ∃ a : ℂ, M = a • 1 := by
  apply scalar_of_tests hn t
  intro u w hw
  let f (v) := (ride n t v).val * M * ((ride n t v)⁻¹).val
  refine continued φ t (f := fun v => f v w emptyIx) (fun v => ?_) (fun c => ?_) u
  · have av := analytic_ride n t v.continuousAt_go_self
      (analyticAt_id.congr v.z_go_near.symm)
    exact ((av.op_mul analyticAt_const).op_mul (analytic_unit_inv av)).op_apply _ _
  · change taylorMatrix (fun s => f (t.ray (φ ∘ c) s)) w emptyIx = 0
    have a := analytic_ride_ray n t (φ ∘ c)
    unfold f
    rw [taylorMatrix_mul (a.op_mul analyticAt_const) (analytic_unit_inv a),
      taylorMatrix_mul a analyticAt_const, taylorMatrix_ride, taylorMatrix_const, taylorMatrix_ride_inv]
    exact h c w hw

/-! ## Scaling and specialization -/

lemma rescale_drive (n : ℕ) (a : ℂ) (d : Coord ι → ℂ) :
    GeneralLinearGroup.map (rescale a) (drive p n t.z d) =
      drive p n t.z (a • d) := by
  apply Units.ext
  change (drive p n t.z d).val.map _ = _
  rw [← taylorMatrix_ride, ← taylorMatrix_ride]
  apply Matrix.ext
  intro w v
  rw [Matrix.map_apply, taylorMatrix_apply, taylorMatrix_apply, rescale_eq_subst]
  have eq := taylorSeries_comp_zero ((analytic_ride_ray n t d).op_apply w v)
    (x := 0) (g := a • id) (analyticAt_const.smul analyticAt_id) (by simp)
  rw [taylorSeries_smul, taylorSeries_id, map_zero, add_zero] at eq
  rw [← eq]
  simp only [Site.ray, Function.comp_def, Pi.smul_apply, id_eq, smul_eq_mul,
    ← mul_smul, mul_comm a]

variable {φ t}
variable {T : Matrix (Ix n ι) (Ix n ι) ℂ⟦X⟧}

lemma Good.scale (h : Good φ t m T) {a : K} (ha : a ≠ 0) :
    Good φ t m (T.map (rescale (φ a))) := by
  intro c w hw
  let A := drive p n t.z (φ ∘ (a⁻¹ • c))
  have eq : GeneralLinearGroup.map (rescale (φ a)) A = drive p n t.z (φ ∘ c) := by
    unfold A
    rw [rescale_drive]
    congr 1
    ext
    simp [← map_mul, ha]
  rw [← eq, ← map_inv]
  let f := rescale (φ a)
  change (A.val.map f * T.map f * (A⁻¹).val.map f) w _ = _
  rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, h _ w hw, map_zero]

open PowerSeries.WithPiTopology in
lemma Good.head (h : Good φ t m T) :
    Good φ t m ((T.map constantCoeff).map C) := by
  have cr : Continuous (fun a => T.map (rescale a)) := by
    apply continuous_matrix
    intro w v
    simp only [Matrix.map_apply]
    refine continuous_iff_continuousAt.mpr fun a => ?_
    rw [ContinuousAt, tendsto_iff_coeff_tendsto]
    simp only [coeff_rescale]
    intro d
    exact (tendsto_id.pow d).mul tendsto_const_nhds
  intro c w hw
  let A := drive p n t.z (φ ∘ c)
  let f (a : ℂ) := (A.val * T.map (rescale a) * (A⁻¹).val) w emptyIx
  have cf : Continuous f := by
    unfold f
    exact ((continuous_const.mul cr).mul continuous_const).matrix_elem _ _
  rw [Matrix.map_map, ← RingHom.coe_comp, ← rescale_zero]
  change f 0 = 0
  have := φ.charZero
  have lim : Tendsto (fun i : ℕ => φ (2⁻¹ ^ i)) atTop (𝓝 0) := by
    simp only [map_pow, map_inv₀, map_ofNat]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  exact tendsto_nhds_unique ((cf.tendsto 0).comp lim)
    (tendsto_const_nhds.congr (fun i => (h.scale (a := 2⁻¹ ^ i) (by simp) c w hw).symm))

lemma Good.zero_head (h : Good φ t m T) (hn : m < n)
    (hz : T emptyIx emptyIx = 0) (w v) :
    constantCoeff (T w v) = 0 := by
  obtain ⟨a,e⟩ := scalar_const φ t hn _ h.head
  have ha : a = 0 := by simpa [hz] using congrArg (fun M => M emptyIx emptyIx) e.symm
  rw [ha, zero_smul] at e
  exact congrArg (fun M => M w v) e

lemma Good.zero (h : Good φ t m T) (hn : m < n)
    (hz : T emptyIx emptyIx = 0) :
    T = 0 := by
  ext w v k
  rw [Matrix.zero_apply, map_zero]
  induction k generalizing T with
  | zero => simpa using h.zero_head hn hz w v
  | succ k ih =>
    obtain ⟨S,rfl⟩ : ∃ S, T = (X : ℂ⟦X⟧) • S := by
      choose a e using fun i j => X_dvd_iff.mpr (h.zero_head hn hz i j)
      exact ⟨Matrix.of a, Matrix.ext fun _ _ => e _ _⟩
    have hs : Good φ t m S := by
      intro c i hi
      have := h c i hi
      rw [mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left X_ne_zero
    rw [Matrix.smul_apply, smul_eq_mul] at hz
    simpa using ih hs ((mul_eq_zero.mp hz).resolve_left X_ne_zero)

lemma Good.scalar (h : Good φ t m T) (hn : m < n) :
    ∃ a : ℂ⟦X⟧, T = a • 1 := by
  refine ⟨T emptyIx emptyIx, sub_eq_zero.mp (Good.zero (φ := φ) (t := t) ?_ hn (by simp))⟩
  intro c w hw
  rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, Units.mul_inv,
    Matrix.sub_apply, h c w hw, Matrix.smul_apply, Matrix.one_apply, ite_eq_right,
    smul_zero, sub_self]
  rintro rfl
  rw [deg_emptyIx] at hw
  exact Nat.not_lt_zero _ hw

variable (φ t)

lemma sep_all (v : Ix n ι → ℂ⟦X⟧)
    (h : ∀ c : Coord ι → K, v ⬝ᵥ ((drive p n t.z (φ ∘ c))⁻¹).val.col emptyIx = 0) :
    v = 0 := by
  have vz : v emptyIx = 0 := by
    have := h 0
    rw [show φ ∘ (0 : Coord ι → K) = 0 from funext fun _ => map_zero φ, drive_zero,
      inv_one, Units.val_one] at this
    exact (congrFun (vecMul_one v).symm emptyIx).trans this
  by_cases hn : n = 0
  · subst n
    funext w
    rw [show w = emptyIx from funext fun i => (len_eq_zero _).mp
      (Nat.eq_zero_of_le_zero (w i).2)]
    exact vz
  let T := Matrix.of (fun _ : Ix n ι => v)
  have ht : Good φ t 0 T := by
    intro c w _
    rw [mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (h c)
  exact funext fun w => congrArg (fun M => M emptyIx w) (ht.zero (Nat.pos_of_ne_zero hn) vz)

lemma cyclic (n : ℕ) :
    ∃ S : Finset (Coord ι → K), S.Nonempty ∧
      ∀ v : Ix n ι → ℂ⟦X⟧,
        (∀ c ∈ S, v ⬝ᵥ (drive p n t.z (φ ∘ c))⁻¹.val.col emptyIx = 0) → v = 0 := by
  classical
  let d (c : Coord ι → K) := (drive p n t.z (φ ∘ c))⁻¹.val.col emptyIx
  obtain ⟨s,hs,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ⟦X⟧)
    (Set.range d)).mp (IsNoetherian.noetherian _)
  choose c hc using show ∀ x : s, ∃ c, d c = x.val from fun x => hs x.prop
  refine ⟨insert 0 (Finset.univ.image c), Finset.insert_nonempty .., fun v h =>
    sep_all φ t v (fun a => ?_)⟩
  have ha : d a ∈ Submodule.span ℂ⟦X⟧ (s : Set _) := e ▸ Submodule.subset_span (Set.mem_range_self _)
  change v ⬝ᵥ d a = 0
  generalize d a = x at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    let y : s := ⟨x,hx⟩
    rw [show x = d (c y) from (hc y).symm]
    exact h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  | zero => exact dotProduct_zero _
  | add _ _ _ _ x y => rw [dotProduct_add, x, y, add_zero]
  | smul _ _ _ x => rw [dotProduct_smul, x, smul_zero]

omit [Fintype ι] [DecidableEq ι] in
lemma lift_center (z : Coord ι → ℂ) (hz : ∀ i, Safe p (z i)) :
    ∃ t : Site p ι, t.z = z := by
  let t : Site p ι := fun i => ⟨p.point (z i),
    .mk (PathConnectedSpace.somePath _ _)⟩
  exact ⟨t, funext fun i => p.z_point (hz i)⟩

end Detect

public theorem ScalarRigidity.of_estimates : ScalarRigidity where
  detect φ p _ _ hn z hz T h := by
    obtain ⟨t,rfl⟩ := Detect.lift_center z hz
    exact Detect.Good.scalar (t := t) (φ := φ) h hn
  cyclic φ p n z hz := by
    obtain ⟨t,rfl⟩ := Detect.lift_center z hz
    exact Detect.cyclic φ t n

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy
