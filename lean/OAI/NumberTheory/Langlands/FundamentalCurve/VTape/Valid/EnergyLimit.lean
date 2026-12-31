module

public import OAI.NumberTheory.Langlands.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Energy
import OAI.NumberTheory.Langlands.Profile.Mass

/-! Degree identity from truncation costs, using a low-mass opposite to
cancel the quadratic term and a universal degree upper bound. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R]

namespace Valid

variable {t : VTape R G} (h : t.Valid)
include h

lemma diagonal_capacity {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (P : LProfile G) :
    (t.k.T u).degree.capacity (t.kernel u P) v =
    (t.k.T v).degree.capacity (t.kernel v P.rev) u := by
  have hr : rk (t.diagonal u v P) = rk (t.diagonal v u P.rev) := by
    rw [h.diagonal_rev hu hv, IsoA.pull_eq_push, Sb.rk_eq, Sb.rk_eq,
      Length.sb_push_monic _ (IsoA.inv_monic _)]
  rw [diagonal, diagonal,
    h.sect.rk_sections hv (h.core_kernel hu P),
    h.sect.rk_sections hu (h.core_kernel hv _)] at hr
  exact mul_left_cancel₀ h.mult_pos.ne' hr

lemma capacity_moment {u : ℝ} (hu : 0 ≤ u) (P : LProfile G) :
    (t.k.T u).degree.capacity (t.kernel u P) P.moment = 0 := by
  rw [h.diagonal_capacity hu P.moment_nonneg,
    t.kernel_bot h.ranks P.moment_nonneg P.rev (by rw [LProfile.mass_rev]), Degree.capacity_bot]

lemma d_kernel_le {u : ℝ} (P : LProfile G) (hu : P.mass ≤ u) :
    (t.k.T u).d (t.kernel u P) ≤ ((-(P.moment * (t.k.mult * (u - P.mass))) : ℝ) : EReal) := by
  have hw := P.mass_nonneg.trans hu
  have hv := (t.k.T u).degree.reward_le_capacity P.moment (le_refl (t.kernel u P))
  rw [Degree.reward, h.rk_kernel hw, max_eq_left (sub_nonneg.mpr hu),
    h.capacity_moment hw] at hv
  rw [← zero_sub, EReal.coe_sub, EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact hv

lemma d_kernel_ge {u : ℝ} (hu : 0 ≤ u) (P : LProfile G) {d : EReal}
    (hd : Tendsto (fun T => (t.k.T u).d (t.k.ker u (P.trunc T))) atTop (𝓝 d)) :
    d ≤ (t.k.T u).d (t.kernel u P) := by
  by_contra! hc
  obtain ⟨_, ha, hb⟩ := exists_between hc
  have hlt := (t.tendsto_ker h.ranks hu P).eventually
    ((t.k.T u).degree.upperSemicontinuous _ _ ha)
  obtain ⟨_, hx, hy⟩ := (hlt.and (hd.eventually (lt_mem_nhds hb))).exists
  exact lt_asymm hx hy

lemma kernel_clip {u : ℝ} (hu : 0 ≤ u) (P : LProfile G) (T : ℝ) :
    t.kernel u (P.clip T) = t.k.ker u (P.trunc T) :=
  t.kernel_ofProfile h.ranks hu _ _

lemma d_kernel_compare (P Q : LProfile G) {u : ℝ} (hu : (P + Q).mass ≤ u) (T : ℝ) :
    (t.k.T u).d (t.kernel u P) + (t.k.T u).d (t.k.ker u ((P+Q).trunc T)) ≤
    (t.k.T u).d (t.k.ker u (P.trunc T)) +
    ((-((P + Q.clip T).moment * (t.k.mult * (u - (P + Q.clip T).mass))) : ℝ) : EReal) := by
  have hw := (P + Q).mass_nonneg.trans hu
  have hi : P ⊓ (P + Q).clip T = P.clip T := by
    ext z; simp only [LProfile.inf_apply, LProfile.clip_apply, LProfile.add_apply]
    split
    · exact min_eq_left (le_add_of_nonneg_right (Q.nonneg _))
    · exact min_eq_right (P.nonneg _)
  have hs : P ⊔ (P + Q).clip T = P + Q.clip T := by
    ext z; simp only [LProfile.sup_apply, LProfile.clip_apply, LProfile.add_apply]
    split
    · exact max_eq_right (le_add_of_nonneg_right (Q.nonneg _))
    · rw [max_eq_left (P.nonneg _), add_zero]
  have hm : (P + Q.clip T).mass ≤ u :=
    (LProfile.mass_mono (show P + Q.clip T ≤ P + Q from add_le_add le_rfl (Q.clip_le T))).trans hu
  rw [← h.kernel_clip hw, ← h.kernel_clip hw]
  apply ((t.k.T u).degree.supermod _ _).trans
  rw [← t.kernel_sup h.ranks hw, ← t.kernel_inf h.ranks hw _ _ (by rwa [hs]), hs, hi]
  exact add_le_add le_rfl (h.d_kernel_le _ hm)

omit h in
private lemma tendsto_add_coe {f g : ℝ → EReal} {a : EReal} {b : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 ↑b)) :
    Tendsto (fun x => f x + g x) atTop (𝓝 (a + ↑b)) :=
  (EReal.continuousAt_add (p := (a,b)) (by simp) (by simp)).tendsto.comp (hf.prodMk_nhds hg)

lemma d_kernel_eq (P Q : LProfile G) {u : ℝ} (hu : (P + Q).mass ≤ u) {d : EReal}
    (hp : Tendsto (fun T => (t.k.T u).d (t.k.ker u (P.trunc T))) atTop (𝓝 d))
    (hq : Tendsto (fun T => (t.k.T u).d (t.k.ker u ((P+Q).trunc T))) atTop
      (𝓝 ((-((P + Q).moment * (t.k.mult * (u - (P + Q).mass))) : ℝ) : EReal))) :
    (t.k.T u).d (t.kernel u P) = d := by
  refine le_antisymm ?_ (h.d_kernel_ge ((P + Q).mass_nonneg.trans hu) P hp)
  let f (Q : LProfile G) := -((P + Q).moment * (t.k.mult * (u - (P + Q).mass)))
  have hr : Tendsto (fun T => (f (Q.clip T) : EReal)) atTop (𝓝 (f Q : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simp only [f, LProfile.mass_add, LProfile.moment_add]
    exact ((tendsto_const_nhds.add Q.tendsto_moment_clip).mul (tendsto_const_nhds.mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.add Q.tendsto_mass_clip)))).neg
  conv_rhs => rw [← EReal.add_sub_cancel_right (a := d) (b := f Q)]
  rw [EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact le_of_tendsto_of_tendsto' (tendsto_add_coe tendsto_const_nhds hq)
    (tendsto_add_coe hp hr) (h.d_kernel_compare P Q hu)

open scoped ENNReal

variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} (ha : HasAffineHeight t.k.height E)
include ha

lemma d_ker {f : Profile G} {u : ℝ} (hu : f.mass < u) (he : E f.signal ≠ ⊤) :
    (t.k.T u).d (t.k.ker u f) =
      ((-(t.k.mult * ((u - f.mass) * f.moment + (E f.signal).toReal)) : ℝ) : EReal) := by
  have hw := f.mass_nonneg.trans hu.le
  have hb : 0 ≤ (u - f.mass) * f.moment :=
    mul_nonneg (sub_nonneg.mpr hu.le)
      (MeasureTheory.integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (f.nonneg z))
  have hn := EReal.neg_nonneg.mpr ((h.neutral hw).nonpos (t.k.ker u f))
  have hh : (-(t.k.T u).d (t.k.ker u f)).toENNReal =
      ENNReal.ofReal (t.k.mult * ((u - f.mass) * f.moment + (E f.signal).toReal)) := by
    rw [ENNReal.ofReal_mul h.mult_pos.le, ENNReal.ofReal_add hb ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal he, ← energyHeight, ← ha f u hu,
      KernelSource.height, ite_eq_left hw,
      ENNReal.mul_div_cancel (by simp [h.mult_pos]) (by simp)]
  rw [← neg_neg ((t.k.T u).d _), ← EReal.coe_toENNReal hn, hh, EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg h.mult_pos.le (add_nonneg hb ENNReal.toReal_nonneg)), EReal.coe_neg]

lemma d_ker_limit {P : LProfile G} {u : ℝ} (hu : P.mass < u)
    (he : ∀ T, E (P.trunc T).signal ≠ ⊤) {c : ℝ}
    (hc : Tendsto (fun T => (E (P.trunc T).signal).toReal) atTop (𝓝 c)) :
    Tendsto (fun T => (t.k.T u).d (t.k.ker u (P.trunc T))) atTop
      (𝓝 ((-(t.k.mult * ((u - P.mass) * P.moment + c)) : ℝ) : EReal)) := by
  have hlt (T : ℝ) : (P.trunc T).mass < u :=
    (LProfile.mass_mono (P.clip_le T)).trans_lt hu
  simp_rw [fun T => h.d_ker ha (hlt T) (he T)]
  exact EReal.tendsto_coe.mpr (tendsto_const_nhds.mul
    (((tendsto_const_nhds.sub P.tendsto_mass_trunc).mul P.tendsto_moment_trunc).add hc)).neg

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Valid
