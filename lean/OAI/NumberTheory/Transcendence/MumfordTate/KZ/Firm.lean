module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ready
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# Firm polynomials

Two preparation lemmas exploiting compactness of the interval:
non-cancelling evaluation and root lifting. The criterion in each is
that a polynomial (respectively its derivative) has no valleys in
absolute value. This condition persists at the boundary; we use this
to get padding (room for the implicit function theorem) at a root.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology


open Polynomial

/-- No valleys, on `(0, b)`. -/
def Firm (p : ℝ[X]) (b : ℝ) : Prop :=
  ∀ x y z, 0 < x → x < y → y < z → z < b →
    min (p.eval x ^ 2) (p.eval z ^ 2) ≤ p.eval y ^ 2

variable {p : ℝ[X]} {b : ℝ}

lemma Firm.C_mul (h : Firm p b) (c : ℝ) : Firm (C c * p) b := by
  intro x y z hx hxy hyz hz
  simp only [eval_mul, eval_C, mul_pow, min_le_iff]
  exact (min_le_iff.mp (h x y z hx hxy hyz hz)).imp
    (fun e => mul_le_mul_of_nonneg_left e (sq_nonneg _))
    (fun e => mul_le_mul_of_nonneg_left e (sq_nonneg _))

lemma firm_of (h : ∀ y ∈ Ioo 0 b, p.eval y = 0 → p = 0)
    (h' : ∀ y ∈ Ioo 0 b, (derivative p).eval y = 0 → derivative p = 0) :
    Firm p b := by
  intro x y z hx hxy hyz hz
  obtain ⟨u, hu, hm⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hxy.trans hyz).le)
      (p.continuousOn.pow 2)
  apply le_trans _ (hm (show y ∈ Icc x z from ⟨hxy.le, hyz.le⟩))
  rcases hu.1.eq_or_lt with rfl | hxu
  · exact min_le_left _ _
  rcases hu.2.eq_or_lt with rfl | huz
  · exact min_le_right _ _
  have he := (hm.isLocalMin (Icc_mem_nhds hxu huz)).hasDerivAt_eq_zero
    ((p.hasDerivAt u).pow 2)
  have hub : u ∈ Ioo 0 b := ⟨hx.trans hxu, huz.trans hz⟩
  simp at he
  rcases he with e|e
  · simp [h u hub e]
  · rw [eq_C_of_derivative_eq_zero (h' u hub e)]
    simp

lemma Firm.ne (h : Firm p b) (hp : p ≠ 0) {y} (hy : y ∈ Ioo 0 b) :
    p.eval y ≠ 0 := by
  have H {l r : ℝ} (hlr : l < r) : ∃ x ∈ Ioo l r, p.eval x ≠ 0 := by
    by_contra! hn
    exact hp (p.eq_zero_of_infinite_isRoot ((Ioo_infinite hlr).mono hn))
  obtain ⟨x, hx, hpx⟩ := H hy.1
  obtain ⟨z, hz, hpz⟩ := H hy.2
  intro e
  have := h x y z hx.1 hx.2 hz.1 hz.2
  rw [e, zero_pow (by decide)] at this
  exact (lt_min (sq_pos_of_ne_zero hpx) (sq_pos_of_ne_zero hpz)).not_ge this

/-- A strict interior root where padding is certified by firm derivative. -/
def Secure (p : ℝ[X]) (y : ℝ) : Prop :=
  p.eval y = 0 ∧ Firm (derivative p) (2*y)

lemma Secure.C_mul {y} (h : Secure p y) (c : ℝ) : Secure (C c * p) y := by
  refine ⟨by simp [h.1], ?_⟩
  rw [derivative_C_mul]
  exact h.2.C_mul c

lemma Secure.ne {y} (h : Secure p y) (hp : p ≠ 0) {z} (hz : z ∈ Ioo 0 (2*y)) :
    (derivative p).eval z ≠ 0 := by
  refine h.2.ne (fun e => hp ?_) hz
  have ee := h.1
  rw [eq_C_of_derivative_eq_zero e, eval_C] at ee
  rw [eq_C_of_derivative_eq_zero e, ee, map_zero]

lemma Secure.unique {y z} (hy : Secure p y) (hz : Secure p z) (hp : p ≠ 0)
    (hy0 : 0 < y) (hz0 : 0 < z) : y = z := by
  wlog h : y ≤ z generalizing y z
  · exact (this hz hy hz0 hy0 (le_of_not_ge h)).symm
  apply h.eq_or_lt.resolve_right
  intro hlt
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_zero hlt p.continuousOn (hy.1.trans hz.1.symm)
  rw [p.deriv] at he
  exact hz.ne hp ⟨hy0.trans hx.1, hx.2.trans (by linarith)⟩ he

/-! ## Polynomials of bounded degree -/

/-- Coefficient tuple to polynomial. -/
def packed {d : ℕ} (a : Fin (d+1) → ℝ) : ℝ[X] :=
  ∑ i, C (a i) * X ^ i.val

lemma packed_coeff {d} (a : Fin (d+1) → ℝ) (i : Fin (d+1)) :
    (packed a).coeff i = a i := by
  simp [packed, finsetSum_coeff, Fin.val_inj]

variable {d : ℕ}

lemma packed_eq (hp : p.natDegree ≤ d) :
    packed (fun i : Fin (d+1) => p.coeff i) = p := by
  unfold packed
  rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i)]
  exact (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)).symm

section

variable {A : Type*} [TopologicalSpace A] {a : A → (Fin (d+1) → ℝ)} {x : A → ℝ}

lemma continuous_eval_packed (ha : Continuous a) (hx : Continuous x) :
    Continuous (fun t => (packed (a t)).eval (x t)) := by
  simp only [packed, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C]
  fun_prop

lemma continuous_deriv_packed (ha : Continuous a) (hx : Continuous x) :
    Continuous (fun t => (derivative (packed (a t))).eval (x t)) := by
  simp only [packed, map_sum, derivative_C_mul, derivative_X_pow,
    eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C]
  fun_prop

lemma closed_firm {p : A → ℝ[X]}
    (hp : ∀ y, Continuous (fun t => (p t).eval y)) (hx : Continuous x) :
    IsClosed {t | Firm (p t) (x t)} := by
  unfold Firm
  iterate 6
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro
  exact isClosed_imp (isOpen_lt continuous_const hx)
    (isClosed_le (((hp _).pow _).min ((hp _).pow _)) ((hp _).pow _))

lemma closed_secure (ha : Continuous a) (hx : Continuous x) :
    IsClosed {t | Secure (packed (a t)) (x t)} :=
  (isClosed_eq (continuous_eval_packed ha hx) continuous_const).inter
    (closed_firm (fun _ => continuous_deriv_packed ha continuous_const)
      (continuous_const.mul hx))

end

lemma closed_has_secure {s : Set ℝ} (hs : IsCompact s) :
    IsClosed {a : Fin (d+1) → ℝ | ∃ x ∈ s, Secure (packed a) x} := by
  have := isCompact_iff_compactSpace.mp hs
  let E := {t : (Fin (d+1) → ℝ) × s | Secure (packed t.1) t.2}
  have h : IsClosed (Prod.fst '' E) :=
    isClosedMap_fst_of_compactSpace E
      (closed_secure continuous_fst (continuous_subtype_val.comp continuous_snd))
  convert h using 1
  ext a
  simp [E]

variable {n : ℕ}

lemma Gate.packed_root {a : BoxSpace n → (Fin (d+1) → ℝ)} {y : BoxSpace n → ℝ}
    (ha : ∀ i, Gate (fun x => a x i)) (hy : ContinuousOn y tile)
    (h : ∀ x ∈ tile, (packed (a x)).eval (y x) = 0 ∧
      (derivative (packed (a x))).eval (y x) ≠ 0) :
    Gate y := by
  let P : MvPolynomial (Option (Fin (d+1))) ℚ :=
    ∑ i, MvPolynomial.X (some i) * MvPolynomial.X none ^ i.val
  refine Gate.root _ ha hy P (fun x hx => ?_)
  have he :
      (fun z : ℝ => MvPolynomial.aeval (fun i => i.elim z (a x)) P) =
      (fun z => (packed (a x)).eval z) := by
    funext z
    simp [P, packed, eval_finsetSum]
  rw [he]
  simpa only [Polynomial.deriv] using h x hx

lemma Gate.packed_one {a : BoxSpace n → (Fin (d+1) → ℝ)}
    (ha : ∀ i, Gate (fun x => a x i)) :
    Gate (fun x => (packed (a x)).eval 1) := by
  simp [packed, eval_finsetSum]
  exact Gate.sum (fun i _ => ha i)

lemma ready_packed_secure {a : BoxSpace n → (Fin (d+1) → ℝ)}
    (ha : ∀ i, Gate (fun x => a x i)) (hne : ∀ x ∈ tile, packed (a x) ≠ 0)
    {y : BoxSpace n → ℝ} {c C : ℝ} (hc : 0 < c)
    (hy : ∀ x ∈ box, y x ∈ Icc c C ∧ Secure (packed (a x)) (y x)) :
    Ready y := by
  have hcont : ContinuousOn a tile := continuousOn_pi.mpr fun i => (ha i).cont
  have he : ∀ x ∈ tile, ∃ z ∈ Icc c C, Secure (packed (a x)) z :=
    from_box (p := fun v => ∃ z ∈ Icc c C, Secure (packed v) z)
      hcont (closed_has_secure isCompact_Icc) fun x hx => ⟨_, hy x hx⟩
  choose! z hz hs using he
  have hp (x) (hx : x ∈ tile) : 0 < z x := hc.trans_le (hz x hx).1
  have hu (x) (hx : x ∈ tile) (w) (hw : w ∈ Icc c C)
      (hs' : Secure (packed (a x)) w) : z x = w :=
    (hs x hx).unique hs' (hne x hx) (hp x hx) (hc.trans_le hw.1)
  have hzcont : ContinuousOn z tile := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    obtain ⟨u, hu₁, hu₂⟩ := continuousOn_iff_isClosed.mp hcont _
      (closed_has_secure ((isCompact_Icc (a := c) (b := C)).inter_right ht))
    refine ⟨u, hu₁, ?_⟩
    rw [← hu₂]
    ext x
    constructor
    · rintro ⟨ht', hx⟩
      exact ⟨⟨_, ⟨hz x hx, ht'⟩, hs x hx⟩, hx⟩
    · rintro ⟨⟨w, ⟨hw, ht'⟩, hs'⟩, hx⟩
      exact ⟨show z x ∈ t by rw [hu x hx w hw hs']; exact ht', hx⟩
  have hg : Gate z :=
    Gate.packed_root ha hzcont fun x hx =>
      ⟨(hs x hx).1, (hs x hx).ne (hne x hx) ⟨hp x hx, by linarith [hp x hx]⟩⟩
  exact (Ready.unit hg (fun x hx => (hp x hx).ne')).congr fun x hx =>
    hu x (box_tile hx) _ (hy x hx).1 (hy x hx).2

/-! ## Normalizing by a dominant coefficient -/

open Asymptotics

def Compare (f g : BoxSpace n → ℝ) : Prop :=
  f =O[𝓟 box] g ∨ g =O[𝓟 box] f

lemma Compare.comp {f g : BoxSpace n → ℝ} (h : Compare f g)
    {m} {τ : BoxSpace m → BoxSpace n} (ht : MapsTo τ box box) :
    Compare (f ∘ τ) (g ∘ τ) := by
  have ht' := tendsto_principal_principal.mpr ht
  exact h.imp (fun h => h.comp_tendsto ht') (fun h => h.comp_tendsto ht')

lemma box_O {f g : BoxSpace n → ℝ} :
    f =O[𝓟 box] g ↔ ∃ C, ∀ x ∈ box, |f x| ≤ C * |g x| :=
  isBigO_iff.trans (exists_congr fun _ => eventually_principal)

lemma max_compare {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → BoxSpace n → ℝ)
    (h : ∀ i j, Compare (f i) (f j)) : ∃ j, ∀ i, f i =O[𝓟 box] f j := by
  let : LE ι := ⟨fun i j => f i =O[𝓟 box] f j⟩
  let : IsTrans ι (· ≤ ·) := ⟨fun _ _ _ => IsBigO.trans⟩
  obtain ⟨j, hj⟩ := finite_univ.exists_maximalFor (id : ι → ι) _ univ_nonempty
  exact ⟨j, fun i => (h i j).elim id (hj.2 (mem_univ i))⟩

structure Clear (d : ℕ) (P : BoxSpace n → ℝ[X]) : Prop where
  degree (x) : x ∈ box → (P x).natDegree ≤ d
  ready (i : Fin (d+1)) : Ready (fun x => (P x).coeff i)
  compare (i j : Fin (d+1)) : Compare (fun x => (P x).coeff i) (fun x => (P x).coeff j)

namespace Clear
variable {P : BoxSpace n → ℝ[X]}

lemma normalize (h : Clear d P) (hne : ¬ ∀ x ∈ box, P x = 0) :
    ∃ (f : BoxSpace n → ℝ) (a : BoxSpace n → (Fin (d+1) → ℝ)),
      Ready f ∧ (∀ i, Gate (fun x => a x i)) ∧ (∀ x ∈ tile, packed (a x) ≠ 0) ∧
      ∀ x ∈ box, f x ≠ 0 ∧ packed (a x) = C (f x)⁻¹ * P x := by
  obtain ⟨j, hj⟩ := max_compare _ h.compare
  have hn : ∀ x ∈ box, (P x).coeff j ≠ 0 := by
    refine (h.ready j).ne_or_zero.resolve_right ?_
    intro hz
    apply hne
    intro x hx
    have he (i : Fin (d+1)) : (P x).coeff i = 0 := by
      obtain ⟨_, hb⟩ := box_O.mp (hj i)
      simpa [hz x hx] using hb x hx
    rw [← packed_eq (h.degree _ hx)]
    simp [packed, he]
  have hg (i : Fin (d+1)) : ∃ g, Gate g ∧
      EqOn (fun x => (P x).coeff i / (P x).coeff j) g box := by
    obtain ⟨B, hb⟩ := box_O.mp (hj i)
    refine ((h.ready i).div (h.ready j)).gate (C := B) (fun x hx => ?_)
    simp only [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (hn x hx))).mpr (hb x hx)
  choose g hg he using hg
  refine ⟨_, (fun x i => g i x), h.ready j, hg, ?_, ?_⟩
  · have hu : ∀ x ∈ tile, g j x = 1 :=
      from_box (p := (· = 1)) (hg j).cont isClosed_singleton fun x hx =>
        (he j hx).symm.trans (div_self (hn x hx))
    intro x hx hz
    have := packed_coeff (fun i => g i x) j
    simp [hz, hu x hx] at this
  · intro x hx
    refine ⟨hn x hx, ?_⟩
    dsimp only
    conv_rhs => rhs; rw [← packed_eq (h.degree _ hx)]
    simp only [packed, ← he _ hx, div_eq_inv_mul, map_mul, Finset.mul_sum, mul_assoc]

lemma eval (h : Clear d P) (hp : ∀ x ∈ box, Firm (P x) 2) :
    Ready (fun x => (P x).eval 1) := by
  by_cases hz : ∀ x ∈ box, P x = 0
  · left; intro x hx; simp [hz x hx]
  obtain ⟨f, a, hf, ha, hn, he⟩ := h.normalize hz
  have firm : ∀ x ∈ tile, Firm (packed (a x)) 2 := by
    apply from_box (p := fun v => Firm (packed v) 2)
      (continuousOn_pi.mpr fun i => (ha i).cont)
      (closed_firm (fun y => continuous_eval_packed continuous_id continuous_const)
        continuous_const)
    intro x hx
    rw [(he x hx).2]
    exact (hp x hx).C_mul _
  refine (hf.mul (Ready.unit (Gate.packed_one ha)
    (fun x hx => (firm x hx).ne (hn x hx) (by norm_num)))).congr ?_
  intro x hx
  simp [(he x hx).2, (he x hx).1]

lemma root (h : Clear d P) (hne : ¬ ∀ x ∈ box, P x = 0)
    {y : BoxSpace n → ℝ} {c C : ℝ} (hc : 0 < c)
    (hy : ∀ x ∈ box, y x ∈ Icc c C ∧ Secure (P x) (y x)) :
    Ready y := by
  obtain ⟨f, a, _, ha, hn, he⟩ := h.normalize hne
  apply ready_packed_secure (C := C) ha hn hc
  intro x hx
  rw [(he x hx).2]
  exact ⟨(hy x hx).1, (hy x hx).2.C_mul _⟩

end Clear

/-! ## How to guarantee firmness -/

/-- Affine substitution with center c and scale s. -/
def shift (p : ℝ[X]) (c s : ℝ) : ℝ[X] :=
  p.comp (C c + C s * X)

lemma shift_eval (p : ℝ[X]) (c s y : ℝ) :
    (shift p c s).eval y = p.eval (c + s * y) := by simp [shift]

lemma shift_coeff (p : ℝ[X]) (c s : ℝ) (i : ℕ) :
    (shift p c s).coeff i = (hasseDeriv i p).eval c * s ^ i := by
  rw [← taylor_coeff, ← comp_C_mul_X_coeff]
  simp [shift, taylor_apply, comp_assoc, add_comm]

lemma shift_degree (p : ℝ[X]) (c s : ℝ) :
    (shift p c s).natDegree ≤ p.natDegree := by
  rw [shift, natDegree_comp]
  apply mul_le_of_le_one_right (Nat.zero_le _)
  exact natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by simp))

lemma shift_deriv (p : ℝ[X]) (c s : ℝ) :
    derivative (shift p c s) = C s * shift (derivative p) c s := by
  simp [shift, derivative_comp]

lemma shift_ne {c s : ℝ} (hp : p ≠ 0) (hs : s ≠ 0) : shift p c s ≠ 0 := by
  intro h
  apply hp
  apply Polynomial.funext
  intro x
  rw [show x = c + s*((x-c)/s) by field_simp; ring, ← shift_eval, h]
  simp

lemma firm_shift {c s : ℝ}
    (h : ∀ y ∈ Ioo 0 b, p.eval (c+s*y) = 0 → p = 0)
    (h' : ∀ y ∈ Ioo 0 b, (derivative p).eval (c+s*y) = 0 → derivative p = 0) :
    Firm (shift p c s) b := by
  apply firm_of
  · intro y hy he
    rw [shift_eval] at he
    simp [shift, h y hy he]
  · intro y hy he
    rw [shift_deriv, eval_mul, eval_C, shift_eval] at he
    rw [shift_deriv]
    rcases mul_eq_zero.mp he with hz|hz
    · simp [hz]
    · simp [shift, h' y hy hz]

lemma secure_shift {z c s : ℝ} (hs : s ≠ 0) (hz : p.eval z = 0)
    (hp : 0 < (z-c)/s)
    (h : ∀ y, |z-y| < |z-c| → (derivative p).eval y = 0 → derivative p = 0)
    (h' : ∀ y, |z-y| < |z-c| →
      (derivative (derivative p)).eval y = 0 → derivative (derivative p) = 0) :
    Secure (shift p c s) ((z-c)/s) := by
  constructor
  · rw [shift_eval, mul_div_cancel₀ _ hs, add_sub_cancel, hz]
  · rw [shift_deriv]
    apply Firm.C_mul
    have near (y) (hy : y ∈ Ioo 0 (2*((z-c)/s))) : |z-(c+s*y)| < |z-c| := by
      rw [← div_lt_div_iff_of_pos_right (abs_pos.mpr hs), ← abs_div, ← abs_div,
        show (z-(c+s*y))/s = (z-c)/s - y by field_simp; ring,
        abs_of_pos hp]
      exact abs_lt.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    exact firm_shift (fun y hy => h _ (near y hy)) (fun y hy => h' _ (near y hy))

end OAI.NumberTheory.Transcendence.Rect
