module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Prime.PrimeBranch
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Preserve
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RadialGauge
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Ultra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Crossing the tie

Tests against a third vertex determine relative states even on the upper branch.
Crossing the tie at a prescribed trivial relative state yields two matrix identities
with the same means (U10).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Prime

open Set Filter Topology _root_.MeasureTheory

attribute [local irreducible] score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {K : Kernel D G} {E : Experiments D}

open scoped Analysis.Langlands.Frobenius
variable {Q : D →ₜ* G} {d : UDual G → ℝ} {p q t : ℝ}

attribute [local irreducible] Edges.score

/-- Two means averaging to identity on all visible types are concentrated at 1. -/
lemma concentrate [AtPrime D] [T2Space G] [RowPW G] [MeasurePW G]
    (H : K.Prime E Q d) (a b : Mean G)
    (h : ∀ X : UDual G, K.amp Q X 1 1 ≠ 0 →
      matrix X a + matrix X b = 1 + 1)
    (g : G) (hg : g ∈ a.support ∨ g ∈ b.support) :
    g = 1 := by
  let m := a.mix b (1/2) (by constructor <;> norm_num)
  have hm : g ∈ m.support := by
    intro f c p e
    erw [Mean.expect_mix] at e
    have u := a.nonneg c p
    have v := b.nonneg c p
    rcases hg with ha|hb
    · exact ha f c p (by linarith)
    · exact hb f c p (by linarith)
  apply H.detect_g
  intro X visible
  have eq : matrix X m = (1:ℂ) • 1 := by
    rw [one_smul]
    refine dual_ext fun l => ?_
    have w := congrArg l (h X visible)
    simp only [map_add,matrix,Mean.dual_cen] at w
    erw [matrix, Mean.dual_cen, Mean.expect_mix]
    linarith
  simpa using matrix_pure X eq (by simp) g hm
private abbrev Factor (G : Type) [Group G] [TopologicalSpace G] :=
  Trio → Trio → UDual G → ℂ

private def Tags (Q : D →ₜ* G) (L : Edges D Trio) (F : Factor G)
    (u : L.space) (x : Trio → G) :=
  ∀ i j, i < j → ∀ X, moment Q X 0 (L.S i j u) = F i j X • X.ρ ((x i)⁻¹ * x j)

private def rel (m : Mean (Trio → G)) (i j : Trio) : Mean G :=
  m.map (fun x => (x i)⁻¹ * x j) ((continuous_apply i).inv.mul (continuous_apply j))

variable [AtPrime D]

private theorem tagged_plan {L C R : Edges D Trio} {l c r : Trio → ℝ}
    (hl : L.Good l) (hc : C.Good c) (hr : R.Good r)
    (comp : L.Comparison C R (1/2) (fun _ _ _ => NTest (slice 0)))
    (A B F : Factor G) (a : ∀ u, ∃ x, Tags Q L A u x)
    (b : ∃ u, Tags Q C B u 1) (f : ∀ u, ∃ x, Tags Q R F u x) :
    ∃ m n : Mean (Trio → G),
      ∀ i j, i < j → ∀ X, A i j X • matrix X (rel m i j) +
        F i j X • matrix X (rel n i j) = B i j X • (1 + 1) := by
  obtain ⟨u, hu⟩ := b
  let cmp : Comparison L.space C.space R.space :=
    ⟨L.mean, C.mean, R.mean, 1/2, _, ⟨by norm_num, by norm_num⟩, comp⟩
  obtain ⟨P⟩ := cmp.plan u (C.mem_support u)
  obtain ⟨m, hm⟩ := P.L.transfer (Tags Q L A) (fun u _ => a u)
  obtain ⟨n, hn⟩ := P.R.transfer (Tags Q R F) (fun u _ => f u)
  refine ⟨m,n, fun i j ij X => dual_ext fun T => ?_⟩
  obtain ⟨p,q,hp,hq,readout⟩ := moment_test Q X 0 T
  have cont {Y : Edges D Trio} {z} (hy : Y.Good z)
      {p} (test : NTest (slice (D := D) 0) p) : Continuous (Y.score i j p) :=
    hy.continuous_score ij.ne ((test.mono (subset_univ _)).finite_allowed ..)
  have expect {p} (test : NTest (slice (D := D) 0) p) :
      (1-1/2) * P.L.expect (L.score i j p) + 1/2 * P.R.expect (R.score i j p) =
        C.score i j p u :=
    P.expect (cmp.marked (cont hl test) (cont hc test) (cont hr test)
      (fun s => Edges.Obs.score s i j p ij.ne test))
  let k (F : Factor G) (x : Trio → G) := T (F i j X • X.ρ ((x i)⁻¹ * x j))
  have ck (F) : Continuous (k F) :=
    T.continuous_of_finiteDimensional.comp
      ((continuous_const (y := F i j X)).smul ((continuous_ρ X).comp
        ((continuous_apply i).inv.mul (continuous_apply j))))
  have eq {Y : Edges D Trio} {z} (hy : Y.Good z) {F} u x (tag : Tags Q Y F u x) :
      Y.score i j p u - Y.score i j q u = k F x := by
    unfold Edges.score
    rw [← readout _ ((hy.local_edge ij.ne u).fin (isCompact_slice _) (by
      rw [finite_allowed]; exact subset_univ _)), tag i j ij]
  have ev (m) (F : Factor G) :
      T (F i j X • matrix X (rel m i j)) = m.expect (k F) := by
    rw [matrix, rel, Mean.cen_map _ _ _ (continuous_ρ X), ← Mean.cen_smul, Mean.dual_cen]
  have mid : C.score i j p u - C.score i j q u = T (B i j X • 1) := by
    simpa [k] using eq hc u 1 hu
  rw [map_add, ev, ev,
    hm (fun x => L.score i j p x - L.score i j q x) _ ((cont hl hp).sub (cont hl hq)) (ck A) (eq hl),
    hn (fun x => R.score i j p x - R.score i j q x) _ ((cont hr hp).sub (cont hr hq)) (ck F) (eq hr),
    Mean.expect_sub, Mean.expect_sub, smul_add, map_add, ← mid, ← expect hp, ← expect hq]
  ring

/-- Equation pair from crossing the tie at one, with third vertex price 1/2. -/
def System (K : Kernel D G) (Q : D →ₜ* G) (ε : ℝ) :=
  ∃ a b : Mean G, ∀ X : UDual G,
    K.amp Q X (1-ε) (1/2) • matrix X a + K.amp Q X 1 (1/2) • matrix X b =
      K.amp Q X 1 (1/2) • (1 + 1) ∧
    K.amp Q X (1-ε) 1 • matrix X a + (K.amp Q X 1 1 + ↑(period D * ε)) • matrix X b =
      K.amp Q X 1 1 • (1 + 1)

variable [T2Space G] [RowPW G] [MeasurePW G]

omit [AtPrime D] [RowPW G] [MeasurePW G] in
private lemma align (m : Mean (Trio → G))
    (h : ∀ g ∈ (rel m 1 2).support, g = 1) :
    rel m 0 1 = rel m 0 2 := by
  have eq x (hx : x ∈ m.support) : x 1 = x 2 :=
    inv_mul_eq_one.mp (h _ (by rw [rel, Mean.support_map]; exact ⟨_, hx, rfl⟩))
  refine Mean.ext fun f cf => ?_
  simp only [rel, Mean.expect_map _ _ _ cf]
  exact m.congr_support (by fun_prop) (by fun_prop) (fun x hx => by rw [eq x hx])
lemma system (H : K.Prime E Q d) (fusion : FusionTheorem)
    (ε : ℝ) (hε : 0 < ε) (h : ε < 1/2) :
    System K Q ε := by
  obtain ⟨B,hb,laws⟩ := H.branch_events fusion
  have he : 0 < 1-ε := by linarith
  have pp : 1 < 1+ε := by linarith
  let F (s) : Factor G := fun i j X => K.amp Q X (price s i) (price s j)
  let R : Factor G := fun i j X =>
    if i = 0 ∧ j = 1 then K.amp Q X 1 1 + ↑(period D * ε) else F 1 i j X
  have tags {s} (hs : 0 < s) {u x} (e : Seen K E s u x) :
      Tags Q (E.atPrice (price s)) (F s) u x := by
    intro i j ij X
    rw [e i j ij.ne]
    exact H.show_zero X (pos hs i) (pos hs j) _ _
  have left u : ∃ x, Tags Q (E.atPrice (price (1-ε))) (F (1-ε)) u x :=
    let ⟨x,e⟩ := H.states he u; ⟨x,tags he e⟩
  have mid : ∃ u, Tags Q (E.atPrice (price 1)) (F 1) u 1 :=
    let ⟨u,e⟩ := H.center; ⟨u,tags zero_lt_one e⟩
  have right v : ∃ x, Tags Q (B (1+ε)) R v x := by
    obtain ⟨u, hv⟩ := laws.track _ pp v
    obtain ⟨x,e⟩ := H.states zero_lt_one u
    refine ⟨x, fun i j ij X => ?_⟩
    unfold R
    split_ifs with p
    · obtain ⟨rfl,rfl⟩ := p
      exact H.upper e hb laws hε hv X
    · have n : ¬isPair 0 1 i j := by
        rintro (a|⟨rfl,rfl⟩)
        · exact p a
        · exact (by decide : ¬(1:Trio) < 0) ij
      rw [← hv i j ij.ne n]
      exact tags zero_lt_one e i j ij X
  have cmp := hb.across ε ⟨hε, by linarith⟩
    (fun i a b => by simp [price,a,b]; linarith)
    (price (1-ε)) rfl (fun i a => by simp [price,a])
  obtain ⟨m,n,c⟩ := tagged_plan (H.ord.good _ (pos he)) (H.ord.good _ (pos zero_lt_one))
    (hb.good _ pp) cmp _ _ _ left mid right
  have pure := H.concentrate (rel m 1 2) (rel n 1 2) (fun X v => by
    apply smul_right_injective _ ((H.amp_ne X zero_lt_one (by norm_num : (0:ℝ) < 1/2)).mpr v)
    dsimp only
    rw [smul_add]
    exact c 1 2 (by decide) X)
  refine ⟨rel m 0 1, rel n 0 1, fun X => ⟨?_, c 0 1 (by decide) X⟩⟩
  rw [align m (fun g hg => pure g (.inl hg)), align n (fun g hg => pure g (.inr hg))]
  exact c 0 2 (by decide) X

private def w (d e : ℝ) := Real.exp (-d * Real.log (1-e))
private def v (d e : ℝ) := (1-e) * Real.exp (-d * (-Real.log (1-e)))

private lemma slopes (d : ℝ) :
    Tendsto (w d) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun e => (w d e - v d e)/e) (𝓝[>] 0) (𝓝 (1 + 2*d)) := by
  have l := (hasDerivAt_id' (0:ℝ)).const_sub 1
  have k := l.log (by norm_num)
  have a : HasDerivAt (w d) d 0 := by
    unfold w
    simpa using (k.const_mul (-d)).exp
  have b : HasDerivAt (v d) (-1 - d) 0 := by
    unfold v
    simpa [sub_eq_add_neg] using! l.mul (k.neg.const_mul (-d)).exp
  have w0 : w d 0 = 1 := by simp [w]
  have v0 : v d 0 = 1 := by simp [v]
  refine ⟨w0 ▸ a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  rw [show 1 + 2*d = d - (-1 - d) by ring]
  have h := (hasDerivAt_iff_tendsto_slope.mp (a.sub b)).mono_left (nhdsGT_le_nhdsNE _)
  exact h.congr' (Eventually.of_forall fun e => by simp [slope_def_field, w0, v0])

variable (H : K.Prime E Q d)
include H

private lemma normalized (fusion : FusionTheorem) (e : ℝ) (he : 0 < e) (h : e < 1/2) :
    ∃ a b : Mean G, ∀ X : UDual G,
      (K.amp Q X 1 1 ≠ 0 → w (d X) e • matrix X a + matrix X b = 1+1) ∧
      ((w (d X) e - v (d X) e)/e) • K.amp Q X 1 1 • matrix X a = period D • matrix X b := by
  obtain ⟨a,b,hb⟩ := H.system fusion e he h
  refine ⟨a,b,fun X => ?_⟩
  obtain ⟨u,t⟩ := hb X
  have hp : 0 < 1-e := by linarith
  have ht : (0:ℝ) < 1/2 := by norm_num
  have scale : K.amp Q X (1-e) (1/2) = w (d X) e • K.amp Q X 1 (1/2) := by
    rw [H.amp_left X hp ht (by linarith), H.amp_left X zero_lt_one ht (by norm_num),
      smul_smul, w, Real.log_one, mul_left_comm (Real.exp _), ← Real.exp_add]
    congr 3
    ring
  have sub (nz : K.amp Q X 1 1 ≠ 0) :
      w (d X) e • matrix X a + matrix X b = 1+1 := by
    apply smul_right_injective _ ((H.amp_ne X zero_lt_one ht).mpr nz)
    dsimp only
    rw [smul_add, smul_comm, ← smul_assoc, ← scale]
    exact u
  refine ⟨sub, ?_⟩
  have eq : K.amp Q X 1 1 • (w (d X) e • matrix X a + matrix X b) =
      K.amp Q X 1 1 • (1 + 1) := by
    by_cases z : K.amp Q X 1 1 = 0
    · simp [z]
    · rw [sub z]
  have v' : K.amp Q X (1-e) 1 = v (d X) e • K.amp Q X 1 1 := by
    rw [H.amp_right X hp zero_lt_one (by linarith), Real.log_one, zero_sub, v]
  rw [v', smul_assoc, add_smul, Complex.coe_smul] at t
  apply smul_right_injective _ he.ne'
  dsimp only
  rw [smul_smul, mul_div_cancel₀ _ he.ne', sub_smul, sub_eq_iff_eq_add,
    smul_smul, mul_comm e]
  rw [smul_add, smul_comm, ← t] at eq
  exact add_right_cancel (eq.trans (by abel))

lemma source (fusion : FusionTheorem) (X : UDual G) :
    (1 + 2*d X) • K.amp Q X 1 1 = (period D : ℂ) := by
  let u := Ultrafilter.of (𝓝[>] (0:ℝ))
  have near : ∀ᶠ e in (u : Filter ℝ), 0 < e ∧ e < 1/2 :=
    Ultrafilter.of_le _ (Ioo_mem_nhdsGT (by norm_num))
  obtain ⟨a,h⟩ := (near.mono fun e he => H.normalized fusion e he.1 he.2).choice
  obtain ⟨b,hb⟩ := h.choice
  obtain ⟨m,hm⟩ := ultra_exists u a
  obtain ⟨n,hn⟩ := ultra_exists u b
  have pure := H.concentrate m n (fun Y v => by
    have la := ((continuous_matrix Y).tendsto _).comp hm
    have lb := ((continuous_matrix Y).tendsto _).comp hn
    have lw := (slopes (d Y)).1.mono_left (Ultrafilter.of_le _)
    rw [← one_smul ℝ (matrix Y m)]
    exact tendsto_nhds_unique_of_eventuallyEq ((lw.smul la).add lb)
      tendsto_const_nhds (hb.mono fun _ g => (g Y).1 v))
  have one (m : Mean G) (h : ∀ g ∈ m.support, g = 1) : matrix X m = 1 :=
    (m.cen_congr_support (continuous_ρ X) (continuous_const (y := 1))
      (fun g hg => by rw [h g hg, map_one])).trans (m.cen_const _)
  have la := ((continuous_matrix X).tendsto _).comp hm
  have lb := ((continuous_matrix X).tendsto _).comp hn
  rw [one m (fun g hg => pure g (.inl hg))] at la
  rw [one n (fun g hg => pure g (.inr hg))] at lb
  apply scalar_inj X
  rw [smul_assoc, Complex.coe_smul]
  exact tendsto_nhds_unique_of_eventuallyEq
    (((slopes (d X)).2.mono_left (Ultrafilter.of_le _)).smul (tendsto_const_nhds.smul la))
    (tendsto_const_nhds.smul lb) (hb.mono fun _ g => (g X).2)

lemma amp_one_ne (fusion : FusionTheorem) (X : UDual G) :
    K.amp Q X 1 1 ≠ 0 := by
  intro e
  have w := H.source fusion X
  rw [e, smul_zero] at w
  exact period_pos.ne (Complex.ofReal_injective (by simpa using w :
    ((0:ℝ):ℂ) = period D))

set_option backward.isDefEq.respectTransparency.types false in
lemma strict (fusion : FusionTheorem) (X : UDual G) (nt : ∃ g, X.ρ g ≠ 1) : 0 < d X := by
  refine (H.nonneg X).lt_of_ne (fun e => ?_)
  obtain ⟨g,hg⟩ := nt
  apply hg
  apply smul_right_injective _ (H.amp_one_ne fusion X)
  refine dual_ext fun T => ?_
  let f := (slice (D := D) 0).indicator (fun b => T (X.ρ (Q b)))
  have cf : Continuous f := (isClopen_slice 0).continuous_indicator
    (T.continuous_of_finiteDimensional.comp ((continuous_ρ X).comp Q.continuous))
  have sf : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_slice 0)
      (fun _ => mem_of_indicator_ne_zero)
  have eq (g : G) : T (K.amp Q X 1 1 • X.ρ g) = ∫ a, f a ∂vol := by
    obtain ⟨a,_,ha⟩ := (finiteHyp D).central
    choose b tb qb using fun n : ℕ => H.addr ⟨a^n,rfl⟩ g⁻¹
    have t n : time (b n) = n * time a := by
      rw [tb]
      induction n with
      | zero => simp
      | succ n ih => simp [pow_succ,time_mul,ih,add_mul]
    have top : Tendsto (time ∘ b) atTop atTop := by
      simpa only [Function.comp_def,t] using tendsto_natCast_atTop_atTop.atTop_mul_const ha
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      (((finiteHyp D).farLaw f cf sf).comp (tendsto_comap_iff.mpr top)) ?_
    filter_upwards [top.eventually (eventually_gt_atTop 0)] with n hn
    change 0 < time (b n) at hn
    let L := T.comp (LinearMap.mulLeft ℝ (X.ρ g))
    have fr : (fun u => f ((b n)⁻¹ * u)) =
        (slice (time (b n))).indicator (fun u => L (X.ρ (Q u))) := by
      classical
      ext u
      simp [f,indicator,slice,time_mul,neg_add_eq_zero,qb,L]
      simp [eq_comm]
    change _ = ∫ u, f ((b n)⁻¹ * u) ∂lam
    rw [fr, integral_indicator (isCompact_slice _).measurableSet, H.positive fusion hn]
    symm
    calc
      _ = L (moment Q X (time (b n)) (K.S 1 1 1 1)) :=
        L.toContinuousLinearMap.integral_comp_comm (int_slice
          (H.slice_fin zero_lt_one zero_lt_one 1 1 _) ((continuous_ρ X).comp Q.continuous))
      _ = _ := by
        rw [H.reveal X zero_lt_one zero_lt_one _ _ ⟨_,rfl⟩, mul_one,
          H.amp_right X zero_lt_one (Real.exp_pos _) (Real.one_le_exp hn.le)]
        simp [← e, L]
  simpa only [map_one] using (eq g).trans (eq 1).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Prime
