module

public import OAI.NumberTheory.Langlands.Price.Expense
public import OAI.NumberTheory.Langlands.Price.NoCap
public import OAI.NumberTheory.Langlands.Price.HoloOn.HoloDef
import OAI.NumberTheory.Langlands.Price.HoloFinite
import OAI.NumberTheory.Langlands.Price.CompareBasic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# A maximum principle for expenses

For a holomorphic price family and varying expense with holomorphic
supports and subadditive along cuts. The function taking the expense
ceiling (operator norm) has no upper cap and thus satisfies the maximum
principle on comparison with real parts of holomorphic functions.

We add an arbitrarily small bonus (in quadrature) using an auxiliary vector
charge sensing all variations locally. To see the no-cap property after
this perturbation, work on sufficiently small disks. For any object with
small dispersion at the center, compare expense divided by charge norm
(using the maximum principle from boundary). On the boundary, covariance
and the mass tangent let us pass from mass to charge norm in the denominator
with error controlled by dispersion at the center.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open Metric Set Filter Topology

variable {C : TriCat.{0}}

/-- Expense hypotheses on a holomorphic price family. -/
public structure Gauge (p : ℂ → Price C) (t : ℂ → C → ℝ) (s : Set ℂ) : Prop where
  holo : HoloOn p s
  expense : ∀ z ∈ s, (p z).Expense (t z)
  subadd : ∀ z ∈ s, (p z).CutSubadd (t z)
  varies : ∀ z ∈ s, ∀ ε > 0, ∀ᶠ w in 𝓝[s] z, ∀ X, |t w X - t z X| ≤ ε * (p z).mass X
  supports : ∀ z ∈ interior s, ∃ u ∈ 𝓝 z, ∀ X, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f u ∧
    ‖f z‖ = t z X ∧ ∀ w ∈ u, ‖f w‖ ≤ t w X

namespace Gauge

variable {p : ℂ → Price C} {t : ℂ → C → ℝ} {s : Set ℂ} (h : Gauge p t s)

include h

public lemma continuousOn : ContinuousOn (fun z => (p z).best (t z)) s :=
  fun z hz => tendsto_best (h.holo.continuousOn z hz) (h.expense z hz)
    (by filter_upwards [self_mem_nhdsWithin] using h.expense) (h.varies z hz)

public lemma mono {u : Set ℂ} (us : u ⊆ s) : Gauge p t u where
  holo := h.holo.mono us
  expense z hz := h.expense z (us hz)
  subadd z hz := h.subadd z (us hz)
  varies z hz ε e := (h.varies z (us hz) ε e).filter_mono (nhdsWithin_mono _ us)
  supports z hz := h.supports z (interior_mono us hz)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : C → E}

omit h in
private lemma support_bonus {z : ℂ} {u : Set ℂ} {f : ℂ → ℂ} (d : DifferentiableOn ℂ f u)
    (a : ℝ) : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g u ∧ ‖g z‖ = bonus a ‖f z‖ ∧
    ∀ w, ‖g w‖ ≤ bonus a ‖f w‖ := by
  let F : ℂ → EuclideanSpace ℂ (Fin 2) := fun w => WithLp.toLp 2 ![(a : ℂ), f w]
  have df : DifferentiableOn ℂ F u := by
    rw [differentiableOn_piLp]
    intro i
    fin_cases i
    · exact differentiableOn_const _
    · exact d
  have norm w : ‖F w‖ = bonus a ‖f w‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (bonus_nonneg ..)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, bonus_sq]
    simp [F]
  obtain ⟨l,n,e⟩ := exists_dual_vector'' ℂ (F z)
  refine ⟨l ∘ F,l.differentiable.comp_differentiableOn df,?_,fun w => ?_⟩
  · rw [Function.comp_apply,e,← norm]; simp
  · rw [← norm]
    exact (l.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) n)

omit [InnerProductSpace ℝ E] in
lemma withBonus (a : ∀ z ∈ s, (p z).BddCharge A) :
    Gauge p (fun z X => bonus ‖A X‖ (t z X)) s where
  holo := h.holo
  expense z hz := (h.expense z hz).withBonus (a z hz).expense
  subadd z hz := (h.subadd z hz).withBonus (cutSubadd_norm (a z hz).charge)
    (h.expense z hz) (a z hz).expense
  varies z hz ε e := (h.varies z hz ε e).mono fun _ b X => (bonus_lipschitz ..).trans (b X)
  supports z hz := by
    obtain ⟨u,uz,b⟩ := h.supports z hz
    refine ⟨u,uz,fun X => ?_⟩
    obtain ⟨f,df,e,l⟩ := b X
    obtain ⟨g,dg,r,n⟩ := support_bonus (z := z) df ‖A X‖
    exact ⟨g,dg,e ▸ r, fun w hw =>
      (n w).trans (bonus_mono (norm_nonneg _) (norm_nonneg _) le_rfl (l w hw))⟩

variable {z : ℂ}

/-- If the variance estimate holds near z, then the local no-cap test follows. -/
private lemma bridge (hz : z ∈ interior s)
    (variance : ∀ᶠ w in 𝓝 z, ∀ X,
      t w X ^ 2 ≤ ((p w).best (t w))^2 * (‖(p w).Z X‖^2 + 2 * (p z).dispersion X)) :
    NoCap (fun w => (p w).best (t w)) z := by
  obtain ⟨u, uz, sp⟩ := h.supports z hz
  have zs := interior_subset hz
  have sn := mem_interior_iff_mem_nhds.mp hz
  have cl := ((h.holo.continuousOn z zs).continuousAt sn).eventually
    ((p z).eventually_close (by norm_num : (0:ℝ) < 1/4))
  refine NoCap.of_disk _ (inter_mem (inter_mem uz sn) (cl.and variance)) ?_
  intro r rp sub g dg bd
  have gp : 0 ≤ (g z).re := by
    rw [← neg_nonpos, ← Complex.neg_re]
    exact disk_re (g := -g) (z := z) rp dg.neg (fun w hw => by
      simpa using (h.expense w (sub (sphere_subset_closedBall hw)).1.2).best_nonneg.trans
        (bd w hw))
  have tlim : Tendsto (fun b => √(1+8*(1-b^2)) * (g z).re) (𝓝[<] 1) (𝓝 (g z).re) := by
    have : ContinuousAt (fun b => √(1+8*(1-b^2)) * (g z).re) 1 := by fun_prop
    simpa using this.continuousWithinAt (s := Iio 1) |>.tendsto
  apply ge_of_tendsto tlim
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (5:ℝ)/6 < 1)] with b hb
  obtain ⟨b₁,b₂⟩ := hb
  let k := √(1+8*(1-b^2))
  have kp : 0 ≤ k := Real.sqrt_nonneg _
  have bq : 0 ≤ 1-b^2 := by nlinarith
  refine (h.expense z zs).best_le_test (h.subadd z zs) (a := k * (g z).re)
    (mul_nonneg kp gp) b₂ ?_
  intro X m pure
  have gap : (p z).dispersion X ≤ (1-b^2) * (p z).mass X ^ 2 := by
    unfold dispersion
    linarith only [pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ b) m.le) pure 2]
  have denom w (hw : w ∈ closedBall z r) : (p z).mass X ≤ 2 * ‖(p w).Z X‖ := by
    linarith only [pure, (sub hw).2.1.quarter_error X,
      (abs_le.mp (abs_norm_sub_norm_le ((p w).Z X) ((p z).Z X))).1,
      mul_le_mul_of_nonneg_right b₁.le m.le]
  have pos w (hw : w ∈ closedBall z r) : 0 < ‖(p w).Z X‖ := by linarith [denom w hw]
  obtain ⟨f,d,e,n⟩ := sp X
  have df : DifferentiableOn ℂ (fun w => f w / (p w).Z X) (closedBall z r) :=
    (d.mono fun _ hw => (sub hw).1.1).div
      ((h.holo.differentiableOn X).mono fun _ hw => (sub hw).1.2)
      (fun w hw => norm_pos_iff.mp (pos w hw))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((p z).norm_Z_le_mass X) (mul_nonneg kp gp))
  have lift w : ((k : ℂ) * g w).re = k * (g w).re := by simp [Complex.mul_re]
  rw [← e, ← div_le_iff₀ (pos z (mem_closedBall_self rp.le)),
      ← norm_div, ← lift]
  refine disk_norm (z := z) (g := fun w => k * g w) (F := fun w => f w / (p w).Z X) rp
    (dg.const_mul (k : ℂ)) df ?_
  intro w hw
  have cw := sphere_subset_closedBall hw
  rw [lift, norm_div, div_le_iff₀ (pos w cw)]
  refine (n w (sub cw).1.1).trans <| le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bd w hw) kp) (norm_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg kp
    (h.expense w (sub cw).1.2).best_nonneg) (norm_nonneg _))
  refine ((sub cw).2.2 X).trans ?_
  rw [mul_pow, mul_comm k, mul_pow, show k^2 = _ from Real.sq_sqrt (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [gap, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m.le (denom w cw) 2) bq]

private lemma bonus_noCap (hz : z ∈ interior s) (a : ∀ w ∈ s, (p w).BddCharge A)
    (sensor : Senses p A z) :
    NoCap (fun w => (p w).best (fun X => bonus ‖A X‖ (t w X))) z := by
  have u := h.withBonus a
  have zs := interior_subset hz
  have sn := mem_interior_iff_mem_nhds.mp hz
  let k := fun w => (p w).best (fun X => bonus ‖A X‖ (t w X))
  obtain ⟨K,kz⟩ := exists_gt (k z)
  have kp := ((u.expense z zs).best_nonneg).trans_lt kz
  let L := 1 / (16*K)
  have l : 0 < L := by unfold L; positivity
  refine u.bridge hz ?_
  filter_upwards [
    sn,
    ((u.continuousOn z zs).continuousAt sn).tendsto.eventually_lt_const kz,
    ((h.holo.continuousOn z zs).continuousAt sn).eventually
      ((p z).eventually_close (by norm_num : (0:ℝ) < 1/4)),
    sensor L l] with w ws kw c dw
  have small : 16 * L * √(k w ^ 2) ≤ 1 := by
    rw [Real.sqrt_sq (u.expense w ws).best_nonneg]
    unfold L
    field_simp
    exact kw.le
  intro X
  rw [bonus_sq]
  refine c.symm.schwarz (a w ws).charge (h.expense w ws).nonneg (h.subadd w ws)
    (sq_nonneg _) ?_ l.le small X (fun Y => dw Y X _ _)
  intro Y
  rw [← bonus_sq, ← mul_pow]
  exact pow_le_pow_left₀ (bonus_nonneg ..) ((u.expense w ws).le Y) _

public lemma noCap (hz : z ∈ interior s) :
    NoCap (fun w => (p w).best (t w)) z := by
  have zs := interior_subset hz
  have sn := mem_interior_iff_mem_nhds.mp hz
  obtain ⟨n,A,hA,sensor⟩ := h.holo.exists_sensor sn
  obtain ⟨K,Kp,b⟩ := hA.bound
  let u := s ∩ {w | (p z).Close (p w) 1 ∧ Senses p A w}
  have uz : u ∈ 𝓝 z := inter_mem sn
    ((((h.holo.continuousOn z zs).continuousAt sn).eventually
      ((p z).eventually_close zero_lt_one)).and sensor)
  have zu := mem_of_mem_nhds uz
  have g := h.mono (show u ⊆ s from inter_subset_left)
  refine NoCap.approx uz ?_
  intro ε e
  obtain ⟨r,rp,small⟩ : ∃ r : ℝ, 0 < r ∧ r * (K * Real.exp 1) ≤ ε := by
    refine ⟨ε / (K * Real.exp 1 + 1), by positivity, ?_⟩
    field_simp
    linarith
  let B := fun X => r • A X
  have q w (hw : w ∈ u) (X) : ‖B X‖ ≤ ε * (p w).mass X := by
    rw [show B X = r • A X from rfl, norm_smul, Real.norm_of_nonneg rp.le]
    calc
      _ ≤ r * (K * (Real.exp 1 * (p w).mass X)) :=
        mul_le_mul_of_nonneg_left ((b X).trans
          (mul_le_mul_of_nonneg_left (hw.2.1.mass' X) Kp)) rp.le
      _ ≤ _ := by rw [← mul_assoc K, ← mul_assoc]; gcongr; exact (p w).mass_nonneg X
  have a w (hw : w ∈ u) : (p w).BddCharge B :=
    ⟨(hA.smul r).charge, ε,e.le,q w hw⟩
  refine ⟨_, (g.withBonus a).continuousOn,
    fun w hw => g.bonus_noCap hw a ((interior_subset hw).2.2.smul rp),
    (g.expense z zu).withBonus_low (a z zu).expense, fun w hw => ?_⟩
  exact ((g.expense w hw).withBonus_high (a w hw).expense).trans
    (add_le_add le_rfl ((a w hw).expense.best_le e.le (q w hw)))

public lemma max_principle (hs : IsCompact s)
    {K : ℝ} (k : 0 ≤ K)
    (bd : ∀ z ∈ frontier s, ∀ X, t z X ≤ K * (p z).mass X)
    (hz : z ∈ s) (X : C) : t z X ≤ K * (p z).mass X :=
  (h.expense z hz).at_best
    (NoCap.max_const (fun _ => h.noCap) hs h.continuousOn
      (fun w hw => (h.expense w (hs.isClosed.frontier_subset hw)).best_le k (bd w hw)) hz) X

end Gauge

open CategoryTheory

variable {ι : Type} [Fintype ι] {D : ι → TriCat.{0}}
  {s : Set ℂ} {p : ℂ → Price C}

/-- The sum of target masses is a valid test. -/
public lemma mass_gauge (hp : HoloOn p s)
    (q : ∀ i, ℂ → Price (D i)) (F : ∀ i, C ⥤ D i)
    (hq : ∀ i, HoloOn (q i) s) (hf : ∀ i, TriCat.Exact (F i))
    (b : ∀ z ∈ s, ∃ K, ∀ X, ∑ i, (q i z).mass ((F i).obj X) ≤ K * (p z).mass X) :
    Gauge p (fun z X => ∑ i, (q i z).mass ((F i).obj X)) s where
  holo := hp
  expense z hz := ⟨fun _ => Finset.sum_nonneg fun _ _ => mass_nonneg .., b z hz⟩
  subadd z _ := by
    intro u X Y Z cut
    dsimp only
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => mass_triangle _ (cut.ext.map (hf i))
  varies z hz ε e := by
    obtain ⟨K,b⟩ := b z hz
    have t : Tendsto (fun d => (Real.exp d - 1) * K) (𝓝[>] 0) (𝓝 0) := by
      have : ContinuousAt (fun d => (Real.exp d - 1) * K) 0 := by fun_prop
      simpa using this.continuousWithinAt (s := Ioi 0) |>.tendsto
    obtain ⟨d,small,dp⟩ := ((t.eventually_le_const e).and
      (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin)).exists
    have c : ∀ᶠ w in 𝓝[s] z, ∀ i, (q i z).Close (q i w) d :=
      eventually_all.mpr fun i => ((hq i).continuousOn z hz).eventually
        ((q i z).eventually_close dp)
    filter_upwards [c] with w cw X
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
      (fun i _ => (cw i).abs_mass _)).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right small ((p z).mass_nonneg X))
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (b X) (by linarith [Real.add_one_le_exp d])
  supports z hz := by
    let u := s ∩ {w | ∀ i, (q i z).Close (q i w) (1/4)}
    have uz : u ∈ 𝓝 z :=
      inter_mem (mem_interior_iff_mem_nhds.mp hz)
        (eventually_all.mpr fun i =>
          (((hq i).continuousOn z (interior_subset hz)).continuousAt
            (mem_interior_iff_mem_nhds.mp hz)).eventually ((q i z).eventually_close (by norm_num)))
    refine ⟨u,uz, fun X => ⟨fun w => ∑ i, (q i z).tangent (q i w).Z ((F i).obj X), ?_,?_,?_⟩⟩
    · exact DifferentiableOn.fun_sum fun i _ =>
        ((hq i).mono inter_subset_left).differentiableOn_tangent
          (fun w hw => (hw.2 i).bddCharge) _
    · simp_rw [tangent_Z]
      rw [← Complex.ofReal_sum, Complex.norm_real]
      exact Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => mass_nonneg ..)
    · exact fun w hw => (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ =>
        (hw.2 i).tangent_norm _)

end OAI.NumberTheory.Langlands.Price
