module

import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Sparse
public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.LatticeSpectra
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Cartan
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Act
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.CompactMoments
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Relative

/-!
# Active twists modulo sparse defects

Any active twist acts exactly as a gate and scalar shift; this equality
persists amplified by any register.

A second-moment bounded pitch representative is obtained by sparse
truncation: capped empirical second moments ↗ the component's squared
distance after taking limits; cap a little below a fixed second moment
budget while editing minimally. Value fields descend using Cartan.

Uses (and extends) prior row law API here.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice Presentation
open Filter Topology Matrix MeasureTheory
open scoped BigOperators BoundedContinuousFunction

variable {ι : Type}

namespace CentroidCosts
variable {C : PriceSystem ι}

section
variable [Hot] {Y : Safe C.mood} {u v : Room C Y} {s : ∀ i, Y i → ℝ}

public lemma Mirror.weak_full (m : Mirror u.val v.val s) :
    Tendsto (fun i => sample (s i)) C.U (𝓝 (relativeP u v)) := by
  obtain ⟨A,hA⟩ := exists_gt (ShiftedLattice.call u v 0 + ShiftedLattice.call v u 0)
  have k : ∀ᶠ i in C.U, HasCost (|·|) (sample (s i)) A := by
    filter_upwards [((m.limits 0).add (m.symm.limits 0)).eventually (ge_mem_nhds hA)] with i hi
    refine ⟨integrable_sample .., ?_⟩
    rw [integral_sample]
    simpa [← Finset.expect_add_distrib, posPart_neg, posPart_add_negPart] using hi
  have cp : IsCompact {μ | HasCost (|·|) μ A} :=
    compact_hasCost continuous_id'.abs (fun _ => abs_nonneg _) (fun R => by
      simpa [abs_le, ← Set.mem_Icc] using isCompact_Icc (a := -R) (b := R)) A
  obtain ⟨μ,h,l⟩ := cp.ultrafilter_le_nhds' (C.ultra.map fun i => sample (s i)) k
  change HasCost (|·|) μ A at h
  change Tendsto (fun i => sample (s i)) C.U (𝓝 μ) at l
  have hm : Integrable id (μ : Measure ℝ) := h.1.mono' measurable_id.aestronglyMeasurable
    (.of_forall fun x => (Real.norm_eq_abs x).le)
  have diff r t : curve μ r - curve μ t = ShiftedLattice.call u v r - ShiftedLattice.call u v t := by
    let g : ℝ →ᵇ ℝ := ⟨⟨fun x => (x-r)⁺ - (x-t)⁺, by fun_prop⟩, |r - t|, by
      intro x y
      change dist ((x-r)⁺ - (x-t)⁺) ((y-r)⁺ - (y-t)⁺) ≤ _
      rw [Real.dist_eq]
      simp only [posPart_def]
      grind⟩
    have q := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp l g
    rw [curve, curve, ← integral_sub (integrable_excess hm _) (integrable_excess hm _)]
    exact tendsto_nhds_unique q (((m.limits r).sub (m.limits t)).congr fun i => by
      rw [integral_sample, ← Finset.expect_sub_distrib]; rfl)
  have e : μ = relativeP u v := by
    apply Subtype.ext
    change (μ : Measure ℝ) = relative u v
    refine curve_inj hm (integrable_relative u v) ?_
    funext r
    have l₁ := (tendsto_curve hm).const_sub (curve μ r)
    have l₂ := (tendsto_curve (integrable_relative u v)).const_sub (curve (relative u v) r)
    simpa only [sub_zero] using tendsto_nhds_unique (l₁.congr fun t => by rw [curve_relative,diff]) l₂
  exact e ▸ l

private lemma selector (m : Mirror u.val v.val s) :
    ∃ D : ∀ i, Finset (Y i), Tendsto
      (fun i => ((D i).card : ℝ) / Fintype.card (Y i)) C.U (𝓝 0) ∧
      Mirror.Modest C (fun i j => if j ∈ D i then 0 else s i j) := by
  obtain ⟨A,hA⟩ := exists_gt (dist u v ^ 2)
  have p : 0 < A := lt_of_le_of_lt (sq_nonneg _) hA
  let ok i (d : Finset (Y i)) := 𝔼 j, (if j ∈ d then 0 else s i j) ^ 2 ≤ A
  choose D inD low using fun i => {d | ok i d}.exists_min_image Finset.card (Set.toFinite _)
    ⟨Finset.univ, show ok i Finset.univ from by simpa [ok] using p.le⟩
  refine ⟨D, tendsto_order.2 ⟨fun a ha => .of_forall fun _ => ha.trans_le (by positivity), ?_⟩,
    A,.of_forall inD⟩
  intro ε he
  obtain ⟨R,hR⟩ := exists_gt (A / ε)
  have r : 0 < R := lt_trans (by positivity) hR
  let g : ℝ →ᵇ ℝ := ⟨⟨fun x => min (x^2) R, by fun_prop⟩, R-0,
    fun x y => Real.dist_le_of_mem_Icc
      ⟨le_min (sq_nonneg _) r.le, min_le_right ..⟩
      ⟨le_min (sq_nonneg _) r.le, min_le_right ..⟩⟩
  have l := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp m.weak_full g
  have lt : ∫ x, g x ∂(relative u v) < A :=
    lt_of_le_of_lt (integral_mono (g.integrable _) (integrable_sq_relative u v)
      fun _ => min_le_left ..) (by rwa [second_relative])
  filter_upwards [l.eventually (ge_mem_nhds lt)] with i hi
  rw [integral_sample] at hi
  let d := Finset.univ.filter fun j => R < s i j ^ 2
  have hd : ok i d := by
    refine le_trans (Finset.expect_le_expect fun j _ => ?_) hi
    change _ ≤ min _ _
    split
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    · next e => exact le_min le_rfl (by simpa [d] using e)
  suffices ((D i).card : ℝ) / Fintype.card (Y i) * R ≤ A from
    lt_of_mul_lt_mul_right (this.trans_lt ((div_lt_iff₀' he).mp hR)) r.le
  calc
    _ ≤ (d.card : ℝ) / Fintype.card (Y i) * R := by have := low i d hd; gcongr
    _ = 𝔼 j, if j ∈ d then R else 0 := by
      rw [Finset.expect_eq_sum_div_card, ← Finset.sum_filter]
      simp [div_mul_eq_mul_div]
    _ ≤ A := by
      refine le_trans (Finset.expect_le_expect fun j _ => ?_) hi
      change _ ≤ min _ _
      split
      · next e => exact le_min (Finset.mem_filter.mp e).2.le le_rfl
      · positivity

end

variable {X Y : Safe C.mood}

private theorem sparse_gate [Hot] (g : Twist X Y) (hg : g.Active C)
    (hv : vol (g.enter C hg (roomO C X)) = 0) :
    ∃ k : AdmissibleGate X Y, ∀ c > (0 : ℝ), ∀ᶠ i in C.U,
      ((g.mat i - k.mat i).rank : ℝ) / Y.dim i ≤ c := by
  classical
  choose a U V ka ne kU kV l r e using fun i => C.fire.cartan (g.field i) (g.surj i)
  let p i j := Real.log (C.v (a i j))
  have wk i j : C.v (a i j) = Real.exp (p i j) :=
    (Real.exp_log (C.v.pos (ne i j))).symm
  have ha i : C.fire.Pitched (g.mat i) (p i) :=
    ValuationType.pitched_factor (l i) (r i) (wk i) (e i)
  obtain ⟨D,hD,b⟩ := selector (Y := Y) (u := roomO C Y) (v := g.enter C hg (roomO C X))
    (g.mirror C (.of_forall ha))
  let d i j := if j ∈ D i then 1 else a i j
  let q i j := if j ∈ D i then 0 else p i j
  have k i j : d i j ∈ C.K := iteInduction (fun _ => one_mem _) fun _ => ka ..
  have nq i j : C.v (d i j) = Real.exp (q i j) := by
    unfold d q; split
    · simp
    · exact wk i j
  let M i := U i * diagonal (d i) * V i
  have en i : InMat C.K (M i) := ((kU i).mul (.diag (k i))).mul (kV i)
  have hp i : C.fire.Pitched (M i) (q i) := ValuationType.pitched_factor (l i) (r i) (nq i) rfl
  choose N en' rgt using fun i => (en i).right (hp i).surj
  let t : Twist X Y := ⟨M,N,rgt,fun i =>
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (g.card_eq i).symm)).mp (rgt i),
    en,en'⟩
  have sp : ∀ c > (0 : ℝ), ∀ᶠ i in C.U, ((g.mat i - M i).rank : ℝ) / Y.dim i ≤ c := by
    intro c hc
    filter_upwards [hD.eventually (ge_mem_nhds hc)] with i hi
    refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Y.dim_pos i).le) hi
    rw [e i, show M i = _ from rfl, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    refine (rank_mul_le_left ..).trans ((rank_mul_le_right ..).trans ?_)
    rw [rank_diagonal, Fintype.card_subtype]
    refine Finset.card_le_card fun j hj => ?_
    by_contra h
    exact (Finset.mem_filter.mp hj).2 (by simp [d, h])
  have money : Mirror.Modest C (Y := Y) (fun i j => C.t i * q i j) := by
    simpa [q, mul_ite] using b
  have m := t.mirror C (.of_forall hp)
  have ht : t.Active C := m.same money
  have lim := Mirror.mean (u := roomO C Y) (v := t.enter C ht (roomO C X)) m
  rw [← g.enter_sparse C t hg ht sp, hv, vol_roomO, sub_zero] at lim
  exact ⟨⟨M,N,t.ok_pitched hp ⟨lim, money⟩,en,en'⟩,sp⟩

end CentroidCosts

namespace Twist
open scoped Kronecker

public lemma sparse_par (C : PriceSystem ι) {X Y : Safe C.mood} (t k : Twist X Y)
    (rk : ∀ c > (0 : ℝ), ∀ᶠ i in C.U, ((t.mat i - k.mat i).rank : ℝ) / Y.dim i ≤ c)
    (Z : Safe C.mood) :
    ∀ c > (0 : ℝ), ∀ᶠ i in C.U,
      (((t.par (.ident Z)).mat i - (k.par (.ident Z)).mat i).rank : ℝ) /
        (Y.prod Z).dim i ≤ c := by
  intro c hc
  filter_upwards [rk c hc] with i hi
  rw [div_le_iff₀ ((Y.prod Z).dim_pos i), Frame.dim_prod Y.toFrame Z.toFrame, ← mul_assoc]
  change MatrixApprox.LowRank (c * Y.dim i * Z.dim i)
    ((t.mat i ⊗ₖ (1 : Matrix (Z i) (Z i) ℂ)) - (k.mat i ⊗ₖ (1 : Matrix (Z i) (Z i) ℂ)))
  rw [← MatrixApprox.sub_kronecker]
  exact MatrixApprox.LowRank.kronecker ((div_le_iff₀ (Y.dim_pos i)).mp hi) (.width _)

/-- A single normalized gate and scalar shift mask any active twist,
even after amplifying by arbitrary registers. -/
public theorem Active.mask [OperatorBounds] {C : PriceSystem ι} {X Y : Safe C.mood}
    {g : Twist X Y} (h : g.Active C) :
    ∃ (k : AdmissibleGate X Y) (s : ℝ),
      (∀ {σ} (x : Zone σ C X), g.act C h x = shift (k.act C x) s) ∧
      ∀ (Z : Safe C.mood) {σ} (w : Zone σ C (X.prod Z)),
        (g.par (.ident Z)).act C (h.par (active_ident C Z)) w =
          shift ((k.par (.ident Z)).act C w) s := by
  let s := vol (g.enter C h (roomO C X))
  let c := C.cash (-s)
  have hc : ∀ i, c i ≠ 0 := C.cash_ne _
  have field : ∀ i, c i ∈ C.K := C.cash_mem _
  -- as in CentroidCosts.Factorization for Mov.
  let t : Twist X Y := {
    mat := fun i => c i • g.mat i
    back := fun i => (c i)⁻¹ • g.back i
    forward := by intro; simp [smul_smul, hc]
    backward := by intro; simp [smul_smul, hc]
    field := fun i => (g.field i).csmul (field i)
    field' := fun i => (g.field' i).csmul (inv_mem (field i)) }
  have fac x : t.move C x = shift (g.move C x) (-s) :=
    move_factor hc (.of_forall fun _ => rfl) (C.tendsto_cash _) x
  let o := roomO C X
  let target := shift (g.enter C h o) (-s)
  have ht : t.Active C := by
    rw [Active, fac]
    exact target.same
  have hv : vol (t.enter C ht o) = 0 := by
    rw [show t.enter C ht o = target from Component.ext (fac _)]
    unfold target
    rw [vol_shift, ← sub_eq_add_neg, sub_eq_zero]
  obtain ⟨k,rk⟩ := CentroidCosts.sparse_gate t ht hv
  refine ⟨k,s,?_,?_⟩
  · intro σ x
    rw [AdmissibleGate.act, ← act_sparse C t k.twist ht (k.active C) rk]
    rw [act_factor (hg := ht) (hg' := h) hc (.of_forall fun _ => rfl) (C.tendsto_cash _)]
    simp
  · intro Z σ w
    rw [AdmissibleGate.act, ← act_sparse C (t.par (.ident Z)) (k.par (.ident Z)).twist
       (ht.par (active_ident C Z))]
    · rw [act_factor (hg := ht.par (active_ident C Z)) (hg' := h.par (active_ident C Z)) hc
        (.of_forall fun i => smul_kronecker ..) (C.tendsto_cash _)]
      simp
    exact sparse_par C t k.twist rk Z

end Twist

-- Bring the DisplacementTheory assembly onto the official assembly path.
public theorem DisplacementTheory.of_prerequisites : DisplacementTheory := .assembly

end OAI.NumberTheory.Transcendence.PeriodBounds
