module

public import OAI.NumberTheory.Langlands.Noise.Cloud
public import OAI.NumberTheory.Langlands.Noise.Double
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import Mathlib.Tactic.LinearCombination

/-!
# Metric calibration from shear and shift estimates

Forecasts are the estimates for integrated profiles, needed also at
intermediate points. Scalar window shifts give distances on a diagonal
flat via tensor and reindexing (finite induction). Simultaneous
diagonalization reduces to that case, by implementing the diagonalizing
frame on both profiles approximately with a common gate on a doubled stack.
-/

public section

noncomputable section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.Noise.Palette

open EN Probability.Langlands.Cov Lab

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {S : Setup E K} {k D : ℕ} {P : Palette S k D}
  {G : Geo finiteKit} (hp : P.Exact) (hG : Physical G)
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
private lemma diag_reindex (t : ι → ℝ) (e : ι ≃ κ) :
    (diag t).reindex e = diag (t ∘ e.symm) := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.diagonal_apply]

private lemma diag_prod (t : ι ⊕ κ → ℝ) :
    diag t = (diag (t ∘ Sum.inl)).prod (diag (t ∘ Sum.inr)) := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.diagonal_apply]

include hp hG

private lemma split_sum (l : ι ⊕ κ → ℕ) (t : ι ⊕ κ → ℝ) :
    push sumGate (P.profile G l (diag t)) =
      P.profile G (l ∘ Sum.inl) (diag (t ∘ Sum.inl)) ⊗ₑ
      P.profile G (l ∘ Sum.inr) (diag (t ∘ Sum.inr)) := by
  conv_lhs =>
    rw [diag_prod, show l = Sum.elim (l ∘ Sum.inl) (l ∘ Sum.inr) by
      funext x; cases x <;> rfl]
  exact hp.prod hG ..

omit hp hG in
private lemma unit_single (l : Unit → ℕ) (t : Unit → ℝ) :
    push singleGate (P.profile G l (diag t)) = P.scalar G (l ()) (t ()) :=
  rfl

private lemma aux (n : ℕ) (hc : Fintype.card ι = n) (l m : ι → ℕ) (t u : ι → ℝ) :
    dist (P.profile G l (diag t)) (P.profile G m (diag u)) ^ 2 =
      ∑ i, dist (P.scalar G (l i) (t i)) (P.scalar G (m i) (u i)) ^ 2 := by
  induction n generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hc
    rw [Subsingleton.elim l m, Subsingleton.elim t u]
    simp
  | succ n ih =>
    let e : ι ≃ Unit ⊕ Fin n := Fintype.equivOfCardEq (by simp [hc, Nat.add_comm])
    rw [← dist_push (reindexGate e), hp.reindex hG, hp.reindex hG, diag_reindex, diag_reindex,
      ← dist_push sumGate, split_sum hp hG, split_sum hp hG, dist_tens_sq]
    conv_rhs =>
      rw [← Equiv.sum_comp e.symm (fun i =>
        dist (P.scalar G (l i) (t i)) (P.scalar G (m i) (u i)) ^ 2),
        Fintype.sum_sum_type, Fintype.sum_unique]
    rw [ih (Fintype.card_fin n), ← dist_push singleGate, unit_single, unit_single]
    rfl

lemma Exact.dist_diag (l m : ι → ℕ) (t u : ι → ℝ) :
    dist (P.profile G l (diag t)) (P.profile G m (diag u)) ^ 2 =
      ∑ i, dist (P.scalar G (l i) (t i)) (P.scalar G (m i) (u i)) ^ 2 :=
  aux hp hG _ rfl l m t u

end OAI.NumberTheory.Langlands.Noise.Palette

namespace OAI.NumberTheory.Langlands.Noise.Cloud

open EN Lab Probability.Langlands.Cov

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {S : Setup E K} {k D : ℕ} {C : Cloud S k D}
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {G : Geo finiteKit}

local notation "A" => Word K k

open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable (C) in
structure Forecast (n : ℕ) : Prop where
  shift {G : Geo finiteKit} (hG : Physical G)
      {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ n)
      {l : ι → ℕ} (hl : ∀ i, Level k (l i)) {Q} (hQ : SmallPt (reach k) Q)
      {s} (hs : |s| ≤ stretch k) {R : Point ι} (h : R.val = Real.exp (2*s) • Q.val) :
    dist (warm (C.palette.profile G l Q) (-s)) (C.palette.profile G l R) ≤
      speed G K k * (loss k * |s|)
  move {G : Geo finiteKit} (hG : Physical G)
      {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ n)
      {l : ι → ℕ} (hl : ∀ i, Level k (l i)) {Q} (hQ : SmallPt (reach k) Q)
      {F e} (hm : C.Move l F e) (hm' : C.Move l F⁻¹ e.symm) :
    dist (push e (C.palette.profile G l Q)) (C.palette.profile G l (F • Q)) ≤
      speed G K k * tiny k / 8

variable (C) in
/-- Entrywise implementation summing into `g`. -/
def Tips (l : ι → ℕ) (m : κ → ℕ) (M : Matrix κ ι ℂ)
    (g : (ι → A) → κ → A) : Prop :=
  ∃ f : κ → ι → A → A, (∀ j i, C.Tip (l i) (m j) (M j i) (f j i)) ∧
    ∀ x j, g x j = ∑ i, f j i (x i)

section
variable {l : ι → ℕ} {m : κ → ℕ} {M : Matrix κ ι ℂ}

omit [Fintype κ] in
lemma tips_arrows {g} (h : C.palette.Arrows l m M g) : C.Tips l m M g :=
  ⟨h.choose, fun j i => .arrow (h.choose_spec.1 j i), h.choose_spec.2⟩

lemma tips_lin (h : ‖M‖ ≤ reach k) :
    C.Tips l m M (C.palette.linMat M) :=
  ⟨fun j i => C.lin (M j i), fun _ _ => .lin ((entry_le ..).trans h), fun _ _ => rfl⟩

omit [Fintype κ] in
private lemma Tips.neg {g} (h : C.Tips l m M g) : C.Tips l m (-M) (-g) := by
  obtain ⟨f,t,e⟩ := h
  exact ⟨-f, fun j i => .neg (t j i), fun x j => by simp [e]⟩
end

variable [DecidableEq ι] [DecidableEq κ] {l : ι ⊕ κ → ℕ}

private lemma Tips.lower {M g} (h : C.Tips (l ∘ Sum.inl) (l ∘ Sum.inr) M g) :
    C.Move l (lower M) (lowerGate g) := by
  obtain ⟨f,t,e⟩ := h
  refine ⟨Sum.elim 0 (fun j => Sum.elim (f j) 0), ?_, ?_⟩
  · rintro (j|j) (i|i) <;> simp [Matrix.one_apply, Tip.zero]
    exact t j i
  · rintro x (j|j) <;> simp [lowerGate_apply, Fintype.sum_sum_type, e]

private lemma Tips.upper {M g} (h : C.Tips (l ∘ Sum.inr) (l ∘ Sum.inl) M g) :
    C.Move l (upper M) (upperGate g) := by
  obtain ⟨f,t,e⟩ := h
  refine ⟨Sum.elim (fun j => Sum.elim 0 (f j)) 0, ?_, ?_⟩
  · rintro (j|j) (i|i) <;> simp [Matrix.one_apply, Tip.zero]
    exact t j i
  · rintro x (j|j) <;> simp [upperGate_apply, Fintype.sum_sum_type, e]

namespace Forecast

variable {n} (h : C.Forecast n) (hG : Physical G)

include h hG

lemma lower_est (hc : Fintype.card (ι ⊕ κ) ≤ n)
    (hl : ∀ i, Level k (l i)) {Q} (hQ : SmallPt (reach k) Q)
    {M g} (ht : C.Tips (l ∘ Sum.inl) (l ∘ Sum.inr) M g) :
    dist (push (lowerGate g) (C.palette.profile G l Q))
      (C.palette.profile G l (lower M • Q)) ≤ speed G K k * tiny k / 8 :=
  h.move hG hc hl hQ ht.lower (by rw [inv_lower, lowerGate_symm]; exact ht.neg.lower)

lemma upper_est (hc : Fintype.card (ι ⊕ κ) ≤ n)
    (hl : ∀ i, Level k (l i)) {Q} (hQ : SmallPt (reach k) Q)
    {M g} (ht : C.Tips (l ∘ Sum.inr) (l ∘ Sum.inl) M g) :
    dist (push (upperGate g) (C.palette.profile G l Q))
      (C.palette.profile G l (upper M • Q)) ≤ speed G K k * tiny k / 8 :=
  h.move hG hc hl hQ ht.upper (by rw [inv_upper, upperGate_symm]; exact ht.neg.upper)

lemma linShear (hc : Fintype.card (ι ⊕ ι) ≤ n)
    {l : ι ⊕ ι → ℕ} (hl : ∀ i, Level k (l i)) :
    C.palette.LinShear G l (reach k) (speed G K k * tiny k / 8) where
  lower hQ _ hM := h.lower_est hG hc hl hQ (tips_lin hM)
  upper hQ _ hM := h.upper_est hG hc hl hQ (tips_lin hM)

end Forecast
end OAI.NumberTheory.Langlands.Noise.Cloud

namespace OAI.NumberTheory.Langlands.Noise.Cloud

open EN Lab Probability.Langlands.Cov

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {S : Setup E K} {k D : ℕ} {C : Cloud S k D}
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {G : Geo finiteKit}

local notation "A" => Word K k

private abbrev radius (k : ℕ) := (k : ℝ) ^ (0.87 : ℝ)

private lemma radius_nonneg : 0 ≤ radius k := Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma speed_nonneg : 0 ≤ speed G K k := Real.sqrt_nonneg _

private lemma aggregate {x y : ι → ℝ} {X Y : ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (xsum : X^2 = ∑ i, (x i)^2) (ysum : Y^2 = ∑ i, (y i)^2)
    {s L : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L) (h : ∀ i, |x i - s * y i| ≤ s * (L * y i)) :
    |X - s * Y| ≤ s * (L * Y) := by
  have upper : X ≤ (s + s*L) * Y := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [xsum, mul_pow, ysum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (hx i) ?_ 2
    linear_combination (abs_le.mp (h i)).2
  have lower : (s - s*L) * Y ≤ X := by
    rcases le_total (s-s*L) 0 with hn|hn
    · exact (mul_nonpos_of_nonpos_of_nonneg hn hY).trans hX
    refine le_of_sq_le_sq ?_ hX
    rw [xsum, mul_pow, ysum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg hn (hy i)) ?_ 2
    linear_combination (abs_le.mp (h i)).1
  exact abs_le.mpr ⟨by linear_combination lower, by linear_combination upper⟩

structure Room (k : ℕ) : Prop where
  wide : 14 * ((k : ℝ) ^ (0.87 : ℝ)) ≤ stretch k
  tall : 4 ≤ bound k

namespace Room
variable (r : Room k)
include r

private lemma wide' : 14 * radius k ≤ stretch k := r.wide

private lemma le : radius k ≤ stretch k := by
  linarith only [r.wide', radius_nonneg (k := k)]

private lemma power : bound k ^ 14 ≤ reach k := by
  rw [bound, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by exact_mod_cast r.wide)

private lemma small [DecidableEq ι] {Q : Point ι} (h : Fits k Q) :
    SmallPt (reach k) Q :=
  ((fits_iff ..).mp h).mono (Real.exp_le_exp.mpr r.le)

private lemma single {t} (ht : |t| ≤ 2 * radius k) :
    SmallPt (reach k) (diag (fun _ : Unit => t)) := by
  have e : SmallPt 1 (1 : Point Unit) := by simpa using (SmallPt.one (ι := Unit))
  have := e.scale ht
  rw [scale_one, mul_one] at this
  exact this.mono (Real.exp_le_exp.mpr (by linarith only [r.wide', radius_nonneg (k := k)]))

end Room

namespace Forecast

open Probability.Langlands

variable {n : ℕ} (h : C.Forecast (2*n+1)) (r : Room k)
  (hp : C.palette.Exact) (hG : Physical G)

include h r hG

private lemma warm_scalar {j} (hj : Level k j) {t u}
    (ht : |t| ≤ 2 * radius k) (hu : |u| ≤ 2 * radius k) :
    dist (warm (C.palette.scalar G j t) (t-u)) (C.palette.scalar G j u) ≤
      speed G K k * (loss k * |t-u|) := by
  have hs : |u-t| ≤ stretch k := (abs_sub _ _).trans ((add_le_add hu ht).trans (by
    linarith only [r.wide', radius_nonneg (k := k)]))
  have he : scale (u-t) (diag (fun _ : Unit => t)) = diag (fun _ => u) := by
    simp [scale_diag]
  have e := h.shift hG (by simp) (fun _ => hj) (r.single ht) hs
    (congrArg Cov.Point.val he.symm)
  rw [neg_sub, abs_sub_comm] at e
  rwa [Palette.scalar, Palette.scalar, ← push_warm, dist_push]

private lemma scalar_dist {j} (hj : Level k j) {t}
    (ht : |t| ≤ 2 * radius k) :
    |dist (C.palette.scalar G j 0) (C.palette.scalar G j t) - speed G K k * (|t|)| ≤
      speed G K k * (loss k * |t|) := by
  have hz : |(0 : ℝ)| ≤ 2 * radius k := (abs_zero ..).le.trans
    (mul_nonneg (by norm_num) radius_nonneg)
  have shift := h.warm_scalar r hG hj ht hz
  rw [sub_zero, dist_comm] at shift
  let x := C.palette.scalar G j t
  have d : dist (warm x t) x = speed G K k * |t| := by
    simpa only [sub_zero, warm_zero, mul_comm, speed] using dist_warm_warm_self x t 0
  rw [← d]
  exact (abs_dist_sub_le _ (warm x t) x).trans shift

include hp

variable [DecidableEq ι] {l : ι → ℕ}

private lemma diag_est (hl : ∀ i, Level k (l i)) {t}
    (ht : ∀ i, |t i| ≤ 2 * radius k) :
    |dist (C.palette.profile G l 1) (C.palette.profile G l (diag t)) -
        speed G K k * dist 1 (diag t)| ≤
      speed G K k * (loss k * dist 1 (diag t)) := by
  rw [← diag_zero]
  refine aggregate (y := fun i => |t i|) (fun _ => dist_nonneg) (fun _ => abs_nonneg _)
    dist_nonneg (by rw [Cov.dist_eq]; exact norm_nonneg _)
    (hp.dist_diag hG l l 0 t) ?_ speed_nonneg (loss_nonneg _)
    (fun i => h.scalar_dist r hG (hl i) (ht i))
  simp only [Cov.dist_diag_sq, Pi.zero_apply, sub_zero, sq_abs]

private lemma around (hι : Fintype.card ι ≤ n) (hl : ∀ i, Level k (l i))
    {Q R} (hQ : SmallPt (bound k) Q) (hR : SmallPt (bound k) R)
    {F : Frame ι} (hF : Short (bound k) F) :
    |dist (C.palette.profile G l Q) (C.palette.profile G l R) -
      dist (C.palette.profile G l (F • Q)) (C.palette.profile G l (F • R))|
      ≤ speed G K k * tiny k := by
  have hc : Fintype.card (ι ⊕ ι) ≤ 2*n+1 := by rw [Fintype.card_sum]; omega
  have s := h.linShear hG hc (l := Sum.elim l l) (Sum.forall.mpr ⟨hl,hl⟩)
  have e := (dist_dist_dist_le ..).trans (add_le_add
    (s.doubleGate_est hp hG r.tall r.power hQ hQ hF)
    (s.doubleGate_est hp hG r.tall r.power hR hQ hF))
  rw [dist_push, dist_tens_tens_right, dist_tens_tens_right, Real.dist_eq] at e
  exact e.trans_eq (by ring)

private lemma dist_est (hι : Fintype.card ι ≤ n) (hl : ∀ i, Level k (l i))
    {Q R} (hQ : SmallPt (bound k) Q) (hR : SmallPt (bound k) R) :
    |dist (C.palette.profile G l Q) (C.palette.profile G l R) - speed G K k * dist Q R| ≤
      speed G K k * (loss k * dist Q R + tiny k) := by
  obtain ⟨F,t,e,f⟩ := simultaneous Q R
  have hF : Short (bound k) F := SmallPt.short (by rwa [e])
  have iq : F⁻¹ • Q = (1 : Point ι) := by rw [← e, inv_smul_smul]
  have ir : F⁻¹ • R = diag t := by rw [← f, inv_smul_smul]
  have hs := hR.smul hF.inv
  have pow : bound k * bound k ^ 2 = Real.exp (3 * radius k) := by
    unfold bound radius
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [ir, pow] at hs
  have ht i : |t i| ≤ 2 * radius k :=
    (hs.abs_diag i).trans (by linarith only [radius_nonneg (k := k)])
  have a := h.around r hp hG hι hl hQ hR hF.inv
  rw [iq, ir] at a
  rw [← Cov.dist_smul Q R F⁻¹, iq, ir]
  exact (abs_sub_le _ _ _).trans
    ((add_le_add a (h.diag_est r hp hG hl ht)).trans_eq (by ring))

end Forecast

private lemma twice : radius k ≤ 2 * radius k := by
  linarith only [radius_nonneg (k := k)]

private lemma eighth : speed G K k * tiny k / 8 ≤ speed G K k * tiny k :=
  div_le_self (mul_nonneg speed_nonneg (tiny_pos _).le) (by norm_num)

/-- Integrated profile estimates imply all palette estimates. -/
lemma Forecast.good {n} (h : C.Forecast (2*n+1)) (r : Room k)
    (hp : C.palette.Exact) (hc : C.palette.Clean) : C.palette.Good n where
  toExact := hp
  toClean := hc
  dist_est hG _ _ _ hi _ hl _ _ hQ hR :=
    h.dist_est r hp hG hi hl ((fits_iff ..).mp hQ) ((fits_iff ..).mp hR)
  scalar_warm hG _ hj _ _ ht hs :=
    h.warm_scalar r hG hj (ht.trans twice) (hs.trans twice)
  profile_warm hG _ _ _ hi _ hl _ _ hQ _ ht e :=
    h.shift hG (hi.trans (by omega)) hl (r.small hQ) (ht.trans r.le) e
  lower_est hG _ _ _ _ _ _ hi hj _ hl _ hQ _ _ hg :=
    (h.lower_est hG (by rw [Fintype.card_sum]; omega) hl
      (r.small hQ) (tips_arrows hg)).trans eighth
  upper_est hG _ _ _ _ _ _ hi hj _ hl _ hQ _ _ hg :=
    (h.upper_est hG (by rw [Fintype.card_sum]; omega) hl
      (r.small hQ) (tips_arrows hg)).trans eighth

end OAI.NumberTheory.Langlands.Noise.Cloud
