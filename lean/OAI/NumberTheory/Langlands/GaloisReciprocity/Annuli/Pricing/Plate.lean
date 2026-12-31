module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing.Radial
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play.Pads

/-!
# Plate geometry
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open  OAI.NumberTheory.Langlands.Digit Real MeasureTheory Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing

open Play

variable {I : Type} {p n : ℕ}

section Pair

variable [Fintype I]

def corr (p : ℕ) (x y : Track I n) :=
  ∑ i, ∑ j, ∫ u, x i j u * y i j u ∂μ p

lemma corr_swap (x y : Track I n) : corr p x y = corr p y x := by
  simp [corr, mul_comm]

lemma corr_smul (x y : Track I n) (a : ℝ) : corr p (a • x) y = a * corr p x y := by
  simp only [corr, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, Finset.mul_sum]

variable {x y z : Track I n}
variable (hx : Regular p x) (hy : Regular p y) (hz : Regular p z)
include hx hy hz

lemma corr_add : corr p (x + y) z = corr p x z + corr p y z := by
  simp only [corr, Pi.add_apply, add_mul, ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    integral_add (((hx i j).mul (hz i j)).integrable) (((hy i j).mul (hz i j)).integrable)

omit hz in lemma energy_add :
    energy p (x + y) = energy p x + energy p y + 2 * corr p x y := by
  have e (u : Track I n) : energy p u = corr p u u := by simp [energy, corr, sq]
  rw [e, e, e, corr_add hx hy (hx.add hy), corr_swap x (x + y), corr_swap y (x + y),
    corr_add hx hy hx, corr_add hx hy hy, corr_swap y x]
  ring
end Pair

namespace Dial

variable (d : Dial p n) (b : ℕ) (c : I → Shade)

/-- Common line: tile-constant scalar. -/
def base : Track I n := fun _ j u => d.X u * (n - ((j.val / b * b : ℕ):ℝ))

/-- The marker line. -/
def hot : Track I n := fun i _ _ => sign (c i) / d.R

/-- Contour half-ray. -/
def dye : Track I n := fun i j u => d.X u * d.t.shape n (c i) j

def plate (a r y : ℝ) := a • d.base b + r • d.hot c + y • d.dye c

lemma base_together (a : ℝ) : Together (a • d.base b : Track I n) :=
  ⟨fun j u => a * (d.X u * (n- ((j.val / b * b:ℕ):ℝ))), rfl⟩

lemma base_reg : Regular p (d.base b : Track I n) := fun _ _ => d.ok.mul (.const _)
lemma hot_reg : Regular p (d.hot c) := fun _ _ => .const _
lemma dye_reg : Regular p (d.dye c) := fun _ _ => d.ok.mul (.const _)

lemma plate_sub (a r y a' r' y') :
    d.plate b c a r y - d.plate b c a' r' y' = d.plate b c (a - a') (r - r') (y - y') := by
  rw [plate, plate, plate, add_sub_add_comm, add_sub_add_comm (_ • _), ←sub_smul, ←sub_smul, ←sub_smul]

lemma plate_reg (a r y) : Regular p (d.plate b c a r y) :=
  (((d.base_reg b).smul _).add ((d.hot_reg c).smul _)).add ((d.dye_reg c).smul _)

lemma dye_good [Fact p.Prime] : Good p (d.dye c) :=
  ⟨d.dye_reg _, fun u _ i _ _ h => mul_le_mul_of_nonneg_left
    ((d.t.strictAnti n (c i)).antitone (Nat.cast_le.mpr h)) (d.xp u).le⟩

lemma tiled [Fact p.Prime] (a r) {y} (hy : 0 ≤ y) :
    Tiled p b (d.plate b c a r y) := by
  apply Tiled.add _ ((d.dye_good c).smul hy).tiled
  refine ⟨((d.base_reg b).smul _).add ((d.hot_reg c).smul _), ?_⟩
  intro u _ i j k _ e
  simp [base, hot, e]

variable [Fintype I]

def gram : Gram where
  pp := d.w * energy p (d.base b : Track I n)
  rr := d.w * energy p (d.hot c)
  yy := d.w * energy p (d.dye c)
  pr := d.w * corr p (d.base b) (d.hot c)
  py := d.w * corr p (d.base b) (d.dye c)
  ry := d.w * corr p (d.hot c) (d.dye c)

lemma eval (a r y) :
    (d.gram b c).eval a r y = d.w * energy p (d.plate b c a r y) := by
  have x := (d.base_reg (I:=I) b).smul a
  have h := (d.hot_reg c).smul r
  have z := (d.dye_reg c).smul y
  have pair (v w : ℝ) (P Q : Track I n) :
      corr p (v • P) (w • Q) = v * (w * corr p P Q) := by
    rw [corr_smul, corr_swap, corr_smul, corr_swap]
  rw [plate, energy_add (x.add h) z, energy_add x h, corr_add x h z]
  simp only [gram, Gram.eval, energy_smul, pair]
  ring

variable [Fact p.Prime]

lemma rr (hc : (∑ i, sign (c i) ^ 2) = 2 * d.T.q) : (d.gram b c).rr = 1 := by
  change d.w * energy p (d.hot c) = _
  simp only [energy, hot, integral_const, mass, smul_eq_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, div_eq_mul_inv,
    ←Finset.mul_sum, ←Finset.sum_mul, hc]
  have := d.rp
  field_simp
  rw [d.rsq]
  ring

/-- Average-energy bound, allowing nonuniform error by digit. -/
lemma energy_control {x : Track I n} (hx : Regular p x) (f : Fin n → ℝ)
    (h : ∀ i j, ∀ u ∈ slit p, (d.R * x i j u) ^ 2 ≤ f j) :
    d.w * energy p x ≤ (Fintype.card I / (2 * d.T.q)) * ((∑ j, f j) / n) := by
  have := d.rp
  have := d.wp
  have := d.T.pos
  have := d.np
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos d.rp)).mp
  rw [mul_assoc, mul_comm (energy p x), ←energy_smul]
  suffices energy p (d.R • x) ≤ Fintype.card I * (logP p * (∑ j, f j)) by
    refine (mul_le_mul_of_nonneg_left this d.wp.le).trans_eq ?_
    rw [d.rsq]
    field_simp
  rw [energy, ←nsmul_eq_mul, ←Finset.card_univ, ←Finset.sum_const, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [←mass, ←smul_eq_mul, ←integral_const]
  exact integral_mono_ae ((hx.smul _ i j).square) (integrable_const _)
    (ae_slit.mono fun u hu => h i j u hu)

def limit (I : Type) [Fintype I] (q : ℝ) (n : ℕ) :=
  (Fintype.card I / (2 * q)) * (n:ℝ) ^ 2

lemma capped {x : Track I n} (hx : Regular p x)
    (h : ∀ i j, ∀ u ∈ slit p, x i j u ∈ Set.Icc 0 (d.X u * n)) :
    d.w * energy p x ≤ limit I d.T.q n := by
  refine le_trans (d.energy_control hx (fun _ => (n:ℝ) ^ 2) ?_) ?_
  · intro i j u hu
    refine pow_le_pow_left₀ (mul_nonneg d.rp.le (h i j u hu).1) ?_ _
    refine (mul_le_mul_of_nonneg_left (h i j u hu).2 d.rp.le).trans ?_
    rw [←mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (d.rx hu)
  · have := d.np
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (by positivity)]
    exact le_rfl

lemma yy : (d.gram b c).yy ≤ limit I d.T.q n :=
  d.capped (d.dye_reg c) fun i j u _ =>
    ⟨mul_nonneg (d.xp u).le (d.t.shape_fin n (c i) j).1,
     mul_le_mul_of_nonneg_left (d.t.shape_fin n (c i) j).2 (d.xp u).le⟩

lemma pp : (d.gram b c).pp ≤ limit I d.T.q n := by
  refine d.capped (d.base_reg b) (fun i j u _ => ?_)
  have h := (Nat.div_mul_le_self j.val b).trans j.isLt.le
  exact ⟨mul_nonneg (d.xp u).le (sub_nonneg.mpr (Nat.cast_le.mpr h)),
    mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (d.xp u).le⟩

private def early (m : ℕ) (j : Fin n) : ℝ := if j.val < m then 1 else 0

private lemma early_nonneg (m) (j : Fin n) : 0 ≤ early m j := by unfold early; split <;> norm_num

private lemma early_sum (m) : ∑ j : Fin n, early m j ≤ m := by
  unfold early
  rw [←Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine Nat.cast_le.mpr ?_
  conv_rhs => rw [←Finset.card_range m]
  exact Finset.card_le_card_of_injOn Fin.val
    (fun _ h => Finset.mem_range.mpr ((Finset.mem_filter.mp h).2)) Fin.val_injective.injOn

variable {b} {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1)
variable (mesh : 1 - 1 / d.g.r ^ 4 ≤ δ) (deep : (b:ℝ) / d.t.D ≤ δ)

include mesh δ0 in
private lemma fade (j : Fin n) {u} (hu : u ∈ slit p) :
    1 - d.R * d.X u * d.t.amp n j ∈ Set.Icc 0 (min 1
      (δ + early d.t.band j + early d.t.band j.rev)) := by
  have s := mul_nonneg d.rp.le (d.xp u).le
  have a := d.signal hu
  refine ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (d.t.amp_le ..) s).trans a), ?_⟩
  have h := sub_le_self 1 (mul_nonneg s (d.t.amp_nonneg n j))
  refine le_min h ?_
  have e := early_nonneg d.t.band j
  have k := early_nonneg d.t.band j.rev
  by_cases l : j.val < d.t.band
  · rw [early, ite_eq_left l]
    linarith
  by_cases r : j.rev.val < d.t.band
  · rw [show early _ j.rev = 1 from ite_eq_left r]
    linarith
  rw [d.t.full]
  · linarith [(d.calibrate hu).1]
  · exact Nat.cast_le.mpr (by omega)
  · rw [Fin.val_rev] at r
    exact_mod_cast (by omega : j.val + d.t.band ≤ n)

private lemma sq_bound {x y t δ a b : ℝ} (hx : x ∈ Set.Icc 0 δ)
    (hy : y ∈ Set.Icc 0 (min 1 (δ + a + b))) (hd : δ ≤ 1)
    (ht : |t| ≤ 1) : (x + t * y) ^ 2 ≤ 4 * δ + 2 * a + 2 * b := by
  have q : |x + t * y| ≤ x + y := (abs_add_le ..).trans (by
    rw [abs_of_nonneg hx.1, abs_mul, abs_of_nonneg hy.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left hy.1 ht))
  have le : |x + t * y| ≤ 2 := q.trans (by linarith [hx.2, (le_min_iff.mp hy.2).1])
  rw [sq, ←abs_mul_abs_self]
  exact (mul_le_mul le q (abs_nonneg _) (by norm_num)).trans
    (by linarith [hx.2, (le_min_iff.mp hy.2).2])

include mesh δ0 δ1 deep

omit [Fintype I] in
private lemma close_point (hb : 0 < b) (i) (j : Fin n) {u} (hu : u ∈ slit p) :
    (d.R * d.plate b c 1 1 (-1) i j u) ^ 2 ≤
      4 * δ + 2 * early d.t.band j + 2 * early d.t.band j.rev := by
  let k : ℝ := j - ((j.val / b * b : ℕ):ℝ)
  have e : d.R * d.plate b c 1 1 (-1) i j u =
      d.R * d.X u * k + sign (c i) * (1 - d.R * d.X u * d.t.amp n j) := by
    have := d.rp
    simp only [plate, one_smul, neg_smul, Pi.add_apply, Pi.neg_apply, base, hot, dye, Taper.shape, k]
    field_simp
    ring
  rw [e]
  refine sq_bound ?_ (d.fade δ0 mesh j hu) δ1 (sign_abs _)
  have ke : k = ((j.val % b:ℕ):ℝ) := sub_eq_iff_eq_add.mpr (by exact_mod_cast
    (show j.val = j.val % b + j.val / b * b by rw [mul_comm, Nat.mod_add_div]))
  rw [ke]
  have a := mul_nonneg d.rp.le (d.xp u).le
  refine ⟨mul_nonneg a (by positivity), (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mod_lt _ hb).le) a).trans (le_trans ?_ deep)⟩
  rw [le_div_iff₀ d.t.dp, mul_right_comm _ _ d.t.D]
  exact mul_le_of_le_one_left (by positivity) (d.signal hu)

lemma close (hb : 0 < b) (edge : (d.t.band:ℝ) / n ≤ δ) :
    (d.gram b c).eval 1 1 (-1) ≤ (Fintype.card I / (2 * d.T.q)) * (8 * δ) := by
  rw [eval]
  refine le_trans (d.energy_control (d.plate_reg _ _ _ _ _) _ (fun i j u hu =>
    d.close_point c δ0 δ1 mesh deep hb i j hu)) ?_
  have := d.T.pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := d.np
  rw [div_le_iff₀ (by positivity)] at edge ⊢
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ←Finset.mul_sum, ←Finset.mul_sum]
  have e : ∑ i : Fin n, early d.t.band i.rev = ∑ i : Fin n, early d.t.band i :=
    Equiv.sum_comp Fin.revPerm _
  rw [e]
  linarith [early_sum (n:=n) d.t.band]

end Dial

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing
