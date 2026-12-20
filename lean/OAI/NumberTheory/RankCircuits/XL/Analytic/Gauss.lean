module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Diagonal

/-!
# Vertical place at infinity

On light functions the Gauss magnitude (for any nonarchimedean
absolute value of the coefficients) exists as an attained maximum.
Indeed the coefficients are `Small` in the sense of the MCurve
library. This gives a nonarchimedean absolute value on the field.

Here also prove its compatibility with upper triangular action
and with isometry of coefficients.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open HahnSeries
variable {v : AbsoluteValue ℂ ℝ}

lemma nonarch_sum {A : Type*} [Field A] {w : AbsoluteValue A ℝ}
    (h : IsNonarchimedean w) {ι : Type*} {s : Finset ι} {f : ι → A}
    {C : ℝ} (hn : 0 ≤ C) (hf : ∀ i ∈ s, w (f i) ≤ C) :
    w (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rwa [Finset.sum_empty, map_zero]
  obtain ⟨i,hi,he⟩ := h.finset_image_add_of_nonempty f hs
  exact he.trans (hf i hi)

/-- An attained maximum coefficient magnitude. -/
structure Peak (v : AbsoluteValue ℂ ℝ) (s : Series) (a : ℝ) : Prop where
  upper (i : ℚ) : v (s.coeff i) ≤ a
  attain : ∃ i, v (s.coeff i) = a

namespace Peak

variable {s t : Series} {a b : ℝ}

lemma least (h : Peak v s a) (hb : ∀ i, v (s.coeff i) ≤ b) : a ≤ b := by
  obtain ⟨i,rfl⟩ := h.attain
  exact hb i

lemma unique (h : Peak v s a) (h' : Peak v s b) : a = b :=
  le_antisymm (h.least h'.upper) (h'.least h.upper)

lemma nonneg (h : Peak v s a) : 0 ≤ a := (v.nonneg _).trans (h.upper 0)

lemma pos (h : Peak v s a) (hn : s ≠ 0) : 0 < a :=
  (v.pos (coeff_order_eq_zero.not.mpr hn)).trans_le (h.upper _)

lemma const (c : ℂ) : Peak v (C c) (v c) where
  upper i := by
    rw [C_apply, coeff_single]
    split
    · exact le_rfl
    rw [map_zero]
    exact v.nonneg _
  attain := ⟨0, by rw [C_apply, coeff_single_same]⟩

lemma zero : Peak v 0 0 := by simpa using (const (v := v) 0)

lemma first (h : Peak v s a) (ha : 0 < a) :
    ∃ i ∈ s.support, v (s.coeff i) = a ∧ ∀ j < i, v (s.coeff j) < a := by
  let I := {i | v (s.coeff i) = a}
  have hs : I ⊆ s.support :=
    fun _ e => v.pos_iff.mp (ha.trans_eq (Eq.symm e))
  have hw := s.isWF_support.mono hs
  have hm := hw.min_mem h.attain
  exact ⟨_, hs hm, hm, fun j hj => lt_of_le_of_ne (h.upper j)
    (fun e => (not_le.mpr hj) (hw.min_le h.attain e))⟩

lemma mul (h : Peak v s a) (h' : Peak v t b) (hv : IsNonarchimedean v) :
    Peak v (s*t) (a*b) := by
  constructor
  · intro k
    rw [coeff_mul]
    refine nonarch_sum hv (mul_nonneg h.nonneg h'.nonneg) fun _ _ => ?_
    rw [map_mul]
    exact mul_le_mul (h.upper _) (h'.upper _) (v.nonneg _) h.nonneg
  by_cases hs : s = 0
  · subst s
    rw [h.unique zero, zero_mul, zero_mul]
    exact zero.attain
  by_cases ht : t = 0
  · subst t
    rw [h'.unique zero, mul_zero, mul_zero]
    exact zero.attain
  have ha := h.pos hs
  have hb := h'.pos ht
  obtain ⟨i,hi,ei,h₁⟩ := h.first ha
  obtain ⟨j,hj,ej,h₂⟩ := h'.first hb
  refine ⟨i+j, ?_⟩
  rw [coeff_mul, hv.apply_sum_eq_of_lt (fun x => s.coeff x.1 * t.coeff x.2) v.map_neg
    ((Finset.mem_antidiagonal (x := (i,j))).mpr ⟨hi,hj,rfl⟩), map_mul, ei, ej]
  rintro ⟨k,l⟩ hm hn
  have e : k+l = i+j := (Finset.mem_antidiagonal.mp hm).2.2
  dsimp
  rw [map_mul, map_mul, ei, ej]
  rcases lt_trichotomy k i with hk | rfl | hk
  · calc
      _ ≤ v (s.coeff k) * b := by gcongr; exact h'.upper _
      _ < _ := mul_lt_mul_of_pos_right (h₁ k hk) hb
  · exact (hn (Prod.ext rfl (add_left_cancel e))).elim
  · have hl : l < j := by
      by_contra! hh
      exact (add_lt_add_of_lt_of_le hk hh).ne e.symm
    calc
      _ ≤ a * v (t.coeff l) := by gcongr; exact h.upper _
      _ < _ := mul_lt_mul_of_pos_left (h₂ l hl) ha

end Peak

variable [Weighted] {x : X}

lemma Light.exists_peak (hx : Light x) (hv : IsNonarchimedean v) :
    ∃ a, Peak v (qxp x) a := by
  classical
  obtain ⟨s,hs,h⟩ := hx.coeff_fin
  obtain ⟨c,hc,hm⟩ := (insert ((qxp x).coeff 0) s).exists_max_image v
    (Finset.insert_nonempty ..)
  have hn : c ∈ Set.range (qxp x).coeff :=
    (Finset.mem_insert.mp hc).elim (fun e => ⟨_, e.symm⟩) (fun e => hs e)
  obtain ⟨i,rfl⟩ := hn
  refine ⟨_, fun j => ?_, i, rfl⟩
  have hj := h j
  generalize (qxp x).coeff j = d at *
  induction hj using Submodule.span_induction with
  | mem z hz => exact hm z (Finset.mem_insert_of_mem hz)
  | zero => rw [map_zero]; exact v.nonneg _
  | add _ _ _ _ ha hb => exact (hv _ _).trans (max_le ha hb)
  | smul n z _ ih =>
    rw [zsmul_eq_mul, map_mul]
    have hn : v (n : ℂ) ≤ 1 :=
      IsNonarchimedean.apply_intCast_le_one (by simp) v.map_one v.map_neg hv
    exact (mul_le_of_le_one_left (v.nonneg _) hn).trans ih

lemma gauss_shapes (hv : IsNonarchimedean v) : OnShapes v (gaussV v) := by
  let g (x) := Classical.epsilon fun a => Peak v (qxp x) a
  have spec (x) (hx : Light x) : Peak v (qxp x) (g x) :=
    Classical.epsilon_spec (hx.exists_peak hv)
  obtain ⟨w,nw,he⟩ := extend_abs g
    ((spec _ .zero).unique (by rw [map_zero]; exact .zero))
    ((spec _ .one).unique (by simpa using Peak.const (v := v) 1))
    (fun x hx hn => (spec x hx).pos ((map_ne_zero qxp).mpr hn))
    (fun x y hx hy => (spec _ (hx.mul hy)).unique (by
      rw [map_mul]; exact (spec x hx).mul (spec y hy) hv))
    (fun x y hx hy => (spec _ (hx.add hy)).least (fun i => by
      rw [map_add, coeff_add]
      exact (hv _ _).trans (max_le_max ((spec x hx).upper i) ((spec y hy).upper i))))
  apply gaussV_spec
  refine ⟨w,nw,fun f hf => ?_⟩
  rw [he _ hf.light]
  have hp := spec _ hf.light
  refine ⟨hp.attain, ?_⟩
  rintro _ ⟨i,rfl⟩
  exact hp.upper i

lemma gauss_nonarch (hv : IsNonarchimedean v) : IsNonarchimedean (gaussV v) :=
  (gauss_shapes hv).1

lemma Light.peak (hx : Light x) (hv : IsNonarchimedean v) :
    Peak v (qxp x) (gaussV v x) := by
  obtain ⟨f,hf,rfl⟩ := hx
  have p := (gauss_shapes hv).2 f hf
  exact ⟨fun i => p.2 ⟨i,rfl⟩, p.1⟩

lemma gauss_const (hv : IsNonarchimedean v) (c) :
    gaussV v (constX c) = v c :=
  ((Light.const c).peak hv).unique (by rw [qxp_constX]; exact .const _)

lemma gauss_value (hv : IsNonarchimedean v) {K} (hx : x ∈ based K) :
    ∃ c ∈ K, gaussV v x = v c := by
  obtain ⟨a,ha,b,hb,ha',hb',_,rfl⟩ := based_light hx
  obtain ⟨i,hi⟩ := (ha'.peak hv).attain
  obtain ⟨j,hj⟩ := (hb'.peak hv).attain
  exact ⟨_, div_mem (mem_based.mp ha i) (mem_based.mp hb j),
    by rw [map_div₀, map_div₀, hi, hj]⟩

lemma light_unit_denom (hv : IsNonarchimedean v) (x : X) :
    ∃ b, Light b ∧ gaussV v b = 1 ∧ Light (x*b) := by
  obtain ⟨b,_,hb,bn,h⟩ := denominator_one x
  obtain ⟨i,hi⟩ := (hb.peak hv).attain
  let c := (qxp b).coeff i
  refine ⟨_, hb.mul (.const c⁻¹), ?_, ?_⟩
  · rw [map_mul, gauss_const hv, map_inv₀, hi]
    exact mul_inv_cancel₀ ((gaussV v).pos bn).ne'
  rw [← mul_assoc]
  exact h.mul (.const _)

lemma Light.gauss_le (hx : Light x) (hv : IsNonarchimedean v) (b : ℝ) :
    gaussV v x ≤ b ↔ ∀ i, v ((qxp x).coeff i) ≤ b :=
  ⟨fun h i => ((hx.peak hv).upper i).trans h, (hx.peak hv).least⟩

lemma Light.gauss_lt (hx : Light x) (hv : IsNonarchimedean v) (b : ℝ) :
    gaussV v x < b ↔ ∀ i, v ((qxp x).coeff i) < b := by
  obtain ⟨i,hi⟩ := (hx.peak hv).attain
  exact ⟨fun h j => ((hx.peak hv).upper j).trans_lt h,
    fun h => hi.symm.trans_lt (h i)⟩

lemma Reads.gauss_bound {N : ℕ} [NeZero N] {s} (h : Reads N x s) (hx : Light x)
    (hv : IsNonarchimedean v) (b : ℝ) :
    gaussV v x ≤ b ↔ ∀ i, v (s.coeff i) ≤ b := by
  rw [hx.gauss_le hv]
  constructor
  · intro h' i
    simpa only [h.coeff] using h' (expn N i)
  · intro h' i
    rw [h]
    by_cases hi : i ∈ Set.range (expn N)
    · obtain ⟨n,rfl⟩ := hi
      rw [widen_coeff]
      exact h' n
    rw [widen_out _ hi, map_zero]
    exact (v.nonneg _).trans (h' 0)

/-- Transport whenever coefficients are matched in magnitude both ways. -/
lemma gauss_match {u : AbsoluteValue ℂ ℝ}
    (hv : IsNonarchimedean v) (hu : IsNonarchimedean u)
    (f : X →+* X) (hl : ∀ x, Light x → Light (f x))
    (h : ∀ x b,
      (∀ i, v ((qxp (f x)).coeff i) ≤ b) ↔ (∀ i, u ((qxp x).coeff i) ≤ b))
    (x) : gaussV v (f x) = gaussV u x := by
  have e (y) (hy : Light y) : gaussV v (f y) = gaussV u y := by
    apply eq_of_forall_ge_iff
    intro b
    rw [(hl y hy).gauss_le hv, hy.gauss_le hu, h]
  obtain ⟨a,b,ha,hb,_,rfl⟩ := light_surj x
  rw [map_div₀, map_div₀, map_div₀, e a ha, e b hb]

lemma gauss_diag {u : AbsoluteValue ℂ ℝ}
    (hv : IsNonarchimedean v) (hu : IsNonarchimedean u)
    (σ : Gal(ℂ/ℚ)) (he : ∀ c, v (σ c) = u c)
    (x) : gaussV v (diagAct σ x) = gaussV u x :=
  gauss_match hv hu _ (fun _ hx => hx.diagonal σ)
    (fun _ _ => by simp only [diagAct_coeff, he]) x

omit [Weighted] in
lemma val_root (v : AbsoluteValue ℂ ℝ) {ζ : ℂ} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    v ζ = 1 :=
  (pow_left_inj₀ (v.nonneg _) zero_le_one hn).mp (by rw [← map_pow, h, map_one, one_pow])

omit [Weighted] in
lemma val_exp (v : AbsoluteValue ℂ ℝ) (r : ℚ) :
    v (Complex.exp (2 * Real.pi * Complex.I * r)) = 1 := by
  have e := congrArg (fun y : ℚ => (y : ℂ)) (Rat.den_mul_eq_num r)
  push_cast at e
  apply val_root v r.den_pos.ne'
  rw [← Complex.exp_nat_mul, mul_left_comm (r.den : ℂ), e, mul_comm,
    Complex.exp_int_mul_two_pi_mul_I]

lemma gauss_line (hv : IsNonarchimedean v)
    {g a b} (h : Line g⁻¹ a b)
    (x) : gaussV v (ratAct g x) = gaussV v x := by
  refine gauss_match hv hv _ (fun _ hx => hx.rat g) ?_ x
  intro y c
  have e (r : ℚ) :
      v ((qxp (ratAct g y)).coeff (a*r)) = v ((qxp y).coeff r) := by
    rw [h.coeff, mul_assoc _ (b : ℂ), ← Rat.cast_mul, map_mul, val_exp, one_mul]
  constructor
  · intro h₁ r
    rw [← e]
    exact h₁ _
  · intro h₁ r
    rw [← mul_div_cancel₀ r h.pos.ne', e]
    exact h₁ _

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
