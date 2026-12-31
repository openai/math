module

public import OAI.NumberTheory.Langlands.Tensor.SpectrumBasic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Approximating functions on the spectrum

Consider functions all of whose positive multiples are differences
of evaluations up to a bounded error (independent of the multiple).
They form a separating lattice. The sup operation is realized by
direct sum, again up to bounded additive error.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Spectrum

variable {X K : Type} [Field K] [Finite X] [Nonempty X] {w : ℝ}

local notation "S" => (spectrum X K w)

def e (x : Test X K) (hx : x ≠ 0) : C(S, ℝ) where
  toFun p := p.val.amount x
  continuous_toFun := by
    apply WithBot.isEmbedding_coe.continuous_iff.mpr
    simp only [Function.comp_def, show ∀ p : S, (↑(p.val.amount x) : WithBot ℝ) = p.val x
      from fun p => p.property.1.coe_amount hx]
    exact (continuous_apply x).comp continuous_subtype_val


def Good (f : C(S, ℝ)) : Prop :=
  ∃ c : ℝ, ∀ t : ℝ, 0 ≤ t →
    ∃ x y : Test X K, x ≠ 0 ∧ y ≠ 0 ∧
      ∀ p : S, |p.val.amount x - p.val.amount y - t * f p| ≤ c

variable {f g : C(spectrum X K w, ℝ)}

theorem Good.neg (h : Good f) : Good (-f) := by
  obtain ⟨c,h⟩ := h
  refine ⟨c, fun t ht => ?_⟩
  obtain ⟨x,y,hx,hy,k⟩ := h t ht
  refine ⟨y,x,hy,hx,fun p => ?_⟩
  rw [← abs_neg, ContinuousMap.neg_apply]
  convert k p using 2
  ring

theorem Good.smul_nonneg (h : Good f) {a : ℝ} (ha : 0 ≤ a) : Good (a • f) := by
  obtain ⟨c,h⟩ := h
  refine ⟨c,fun t ht => ?_⟩
  simpa only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc] using h (t*a) (mul_nonneg ht ha)

theorem Good.smul (h : Good f) (a : ℝ) : Good (a • f) := by
  rcases le_total 0 a with ha | ha
  · exact h.smul_nonneg ha
  · simpa using (h.smul_nonneg (neg_nonneg.mpr ha)).neg

theorem Good.add (hf : Good f) (hg : Good g) : Good (f + g) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  refine ⟨c+d,fun t ht => ?_⟩
  obtain ⟨x,y,hx,hy,k⟩ := hc t ht
  obtain ⟨u,v,hu,hv,l⟩ := hd t ht
  refine ⟨x*u,y*v,mul_ne_zero hx hu,mul_ne_zero hy hv,fun p => ?_⟩
  rw [p.property.1.amount_mul hx hu, p.property.1.amount_mul hy hv, ContinuousMap.add_apply]
  refine le_trans ?_ (add_le_add (k p) (l p))
  rw [add_sub_add_comm, mul_add, add_sub_add_comm]
  exact abs_add_le ..

theorem Good.pos (hf : Good f) : Good (f ⊔ 0) := by
  obtain ⟨c,hc⟩ := hf
  refine ⟨w * Real.log 2 + c,fun t ht => ?_⟩
  obtain ⟨x,y,hx,hy,k⟩ := hc t ht
  have hxy : x + y ≠ 0 := fun e => hx (Test.add_zero_iff.mp e).1
  refine ⟨x+y,y,hxy,hy,fun p => ?_⟩
  have hp := p.property.1
  have lo := max_le (hp.of_restricts (.incl x y)) (hp.of_restricts (by rw [add_comm]; exact .incl y x))
  have hi := hp.add_le x y
  rw [p.property.2] at hi
  rw [← hp.coe_amount hxy, ← hp.coe_amount hx, ← hp.coe_amount hy, ← WithBot.coe_max] at lo hi
  rw [WithBot.coe_le_coe] at lo
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at hi
  rw [ContinuousMap.sup_apply, ContinuousMap.zero_apply, mul_max_of_nonneg _ _ ht, mul_zero]
  let a := p.val.amount x - p.val.amount y
  refine (abs_sub_le _ (max a 0) _).trans (add_le_add ?_ ?_)
  · rw [show max a 0 = max (p.val.amount x) (p.val.amount y) - p.val.amount y by
      rw [← max_sub_sub_right, sub_self]]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact (abs_max_sub_max_le_max ..).trans
      (max_le (k p) (by simpa using (abs_nonneg _).trans (k p)))

theorem Good.sup (hf : Good f) (hg : Good g) : Good (f ⊔ g) := by
  have h := (hf.add hg.neg).pos.add hg
  rwa [sup_add, zero_add, neg_add_cancel_right] at h

theorem Good.inf (hf : Good f) (hg : Good g) : Good (f ⊓ g) := by
  simpa [neg_sup] using (hf.neg.sup hg.neg).neg

variable [CompactSpace (spectrum X K w)]

theorem good_e (x : Test X K) (hx : x ≠ 0) : Good (e (w := w) x hx) := by
  refine ⟨‖e (w := w) x hx‖, fun t ht =>
    ⟨x^⌊t⌋₊,1,pow_ne_zero _ hx,one_ne_zero,fun p => ?_⟩⟩
  change |_ - t * p.val.amount x| ≤ _
  rw [p.property.1.amount_pow hx, p.property.1.amount_one, sub_zero, ← sub_mul, abs_mul]
  have h : |(⌊t⌋₊:ℝ)-t| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one t], by linarith [Nat.floor_le ht]⟩
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans ((e x hx).norm_coe_le_norm p)

variable (hw : 0 < w)
include hw

theorem good_const (a : ℝ) : Good (ContinuousMap.const S a) := by
  have h := (good_e (X := X) (K := K) (w := w) 2 Test.two_ne).smul (a / (w * Real.log 2))
  convert h
  ext p
  change a = _ * p.val.amount 2
  have h2 := p.property.2
  rw [← p.property.1.coe_amount Test.two_ne, WithBot.coe_eq_coe] at h2
  rw [h2, div_mul_cancel₀ _ (mul_pos hw (Real.log_pos (by norm_num))).ne']

theorem dense : closure {f : C(S, ℝ) | Good f} = ⊤ := by
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨_,good_const hw 0⟩
    (fun _ hf _ hg => Good.inf hf hg) (fun _ hf _ hg => Good.sup hf hg) ?_
  intro v p q
  by_cases hp : p = q
  · subst q
    exact ⟨_,good_const hw (v p),rfl,rfl⟩
  obtain ⟨x,hx⟩ : ∃ x, p.val x ≠ q.val x :=
    not_forall.mp fun h => hp (Subtype.ext (funext h))
  have hx0 : x ≠ 0 := fun h => hx ((p.property.1.bot.mpr h).trans (q.property.1.bot.mpr h).symm)
  rw [← p.property.1.coe_amount hx0, ← q.property.1.coe_amount hx0,
    Ne, WithBot.coe_eq_coe] at hx
  let a := (v p - v q) / (p.val.amount x - q.val.amount x)
  have h : a * (p.val.amount x - q.val.amount x) = v p - v q :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
  refine ⟨_, ((good_e x hx0).smul a).add (good_const hw (v q - a * q.val.amount x)), ?_, ?_⟩
  · change a * p.val.amount x + _ = _
    rw [ContinuousMap.const_apply]
    linarith
  · exact add_sub_cancel ..

open Filter

theorem eventual (f : C(S, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ x y : Test X K, x ≠ 0 ∧ y ≠ 0 ∧
      ∀ p : S, |(p.val.amount x - p.val.amount y)/m - f p| < ε := by
  have h : f ∈ closure {g | Good g} := by rw [dense hw]; trivial
  obtain ⟨g,⟨c,hc⟩,hg⟩ := Metric.mem_closure_iff.mp h _ (half_pos hε)
  obtain ⟨n,hn⟩ := exists_nat_gt (c / (ε/2))
  filter_upwards [eventually_gt_atTop n] with m hm
  have hp : (0:ℝ) < m := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le n) hm
  obtain ⟨x,y,hx,hy,k⟩ := hc m hp.le
  refine ⟨x,y,hx,hy,fun p => (abs_sub_le _ (g p) _).trans_lt ?_⟩
  have h₁ : |g p - f p| < ε / 2 := by
    rw [← Real.dist_eq, dist_comm]
    exact (ContinuousMap.dist_lt_iff (half_pos hε)).mp hg p
  have h₂ : |(p.val.amount x - p.val.amount y)/m - g p| < ε / 2 := by
    rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    refine (k p).trans_lt ?_
    rw [mul_comm, ← div_lt_iff₀ (half_pos hε)]
    exact hn.trans (by exact_mod_cast hm)
  exact (add_lt_add h₂ h₁).trans_eq (add_halves _)

public theorem approximate {ι : Type} [Finite ι] (f : ι → S → ℝ) (hf : ∀ i, Continuous (f i))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (C : Test X K) (D : ι → Test X K),
      0 < m ∧ C ≠ 0 ∧ (∀ i, D i ≠ 0) ∧ ∀ i (p : Price X K) (hp : p ∈ spectrum X K w),
        |(p.amount (D i) - p.amount C) / m - f i ⟨p,hp⟩| < ε := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.mpr (fun i => eventual hw ⟨_,hf i⟩ ε hε))).exists
  choose x y hx hy hxy using h
  let z i := ∏ j ∈ Finset.univ.erase i, y j
  have hz (i) : z i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => hy _)
  refine ⟨m,∏ i, y i,fun i => x i * z i,hm,
    Finset.prod_ne_zero_iff.mpr (fun _ _ => hy _),
    fun i => mul_ne_zero (hx i) (hz i), fun i p hp => ?_⟩
  have e : y i * z i = ∏ j, y j := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  rw [← e, hp.1.amount_mul (hx i) (hz i), hp.1.amount_mul (hy i) (hz i),
    add_sub_add_right_eq_sub]
  exact hxy i ⟨p,hp⟩

end OAI.NumberTheory.Langlands.Tensor.Spectrum
