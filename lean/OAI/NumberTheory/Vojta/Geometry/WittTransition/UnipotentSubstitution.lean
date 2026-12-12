module

import OAI.NumberTheory.ABC.Witt.WeightsSubst
public import OAI.NumberTheory.Vojta.Geometry.WittTransition.Filtration
public import OAI.NumberTheory.Vojta.Geometry.WittTransition.ImplicitCriterion
public import OAI.NumberTheory.Vojta.Geometry.JetCounting.MonomialCosts

/-!
# Elementary moves for unipotent substitutions and linear changes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (S : Finset R) {σ I : Type} {p m : ℕ}

/-- Cost filtration. -/
def costFil : EnergyFiltration R where
  has d x := x ∈ cost k S d
  zero := Submodule.zero_mem _
  weaken h le := cost_mono le h
  add := Submodule.add_mem _
  neg := Submodule.neg_mem _
  one := one_mem_cost le_rfl
  mul := mul_mem_cost

lemma exps_induction {P : (σ →₀ ℕ) → Prop} (e : σ →₀ ℕ)
    (zero : P 0) (step : ∀ e i, P e → P (e + Finsupp.single i 1)) : P e := by
  refine Finsupp.induction₂ e zero ?_
  intro i n e _ hn ih
  clear hn
  induction n with
  | zero => simpa using ih
  | succ n ih' =>
    rw [Finsupp.single_add, ← add_assoc]
    exact step _ _ ih'

lemma monomial_succ (e : σ →₀ ℕ) (i : σ) :
    monomial (e + Finsupp.single i 1) (1 : R) = monomial e 1 * X i := by
  rw [X, monomial_mul_monomial, mul_one]

section
variable (w : σ → ℝ) (u : σ → MvPolynomial σ R)
local notation "F" => EnergyFiltration.poly (costFil k S) w

lemma subst_monomial_cost (hu : ∀ i, (F).has (w i) (u i)) (e : σ →₀ ℕ) :
    (F).has (Finsupp.weight w e) (aeval (R := R) u (monomial e 1)) := by
  induction e using exps_induction with
  | zero => simpa using (F).one
  | step e i ih =>
    rw [monomial_succ, map_mul, aeval_X, map_add]
    exact (F).mul ih (by simpa [Finsupp.weight_apply] using hu i)

private lemma subst_diff (hu : ∀ i, (F).has (w i - 1) (u i - X i)) (e : σ →₀ ℕ) :
    (F).has (Finsupp.weight w e - 1) (aeval (R := R) u (monomial e 1) - monomial e 1) := by
  have hu' (i) : (F).has (w i) (u i) := by
    rw [← sub_add_cancel (u i) (X i)]
    exact (F).add ((F).weaken (hu i) (by linarith)) ((costFil k S).poly_X _ _)
  induction e using exps_induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, sub_self]
    exact (F).zero
  | step e i ih =>
    rw [monomial_succ, map_mul, aeval_X, map_add]
    have h := subst_monomial_cost k S w u hu' e
    rw [show Finsupp.weight w (Finsupp.single i 1) = w i by simp [Finsupp.weight_apply],
      ← sub_add_sub_cancel _ (aeval (R := R) u (monomial e 1) * (X i : MvPolynomial _ R)),
      ← mul_sub, ← sub_mul]
    exact (F).add ((F).weaken ((F).mul h (hu i)) (by linarith))
      ((F).weaken ((F).mul ih ((costFil k S).poly_X _ _)) (by linarith))

lemma subst_injective (hu : ∀ i, (F).has (w i - 1) (u i - X i)) :
    Function.Injective (aeval (R := R) u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra hn
  classical
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (Finsupp.weight w)
    (Finset.nonempty_iff_ne_empty.mpr (by simpa))
  have h : (aeval u f - f).coeff m = 0 := by
    rw [f.as_sum, map_sum, ← Finset.sum_sub_distrib, coeff_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have hb := subst_diff k S w u hu e m
    change _ ∈ cost k S _ at hb
    rw [cost_eq_bot, Submodule.mem_bot] at hb
    swap
    · linarith [hmax e he]
    rw [show monomial e (f.coeff e) = f.coeff e • monomial e (1 : R) by
        rw [← map_smul, smul_eq_mul, mul_one],
      map_smul, ← smul_sub, coeff_smul, hb, smul_zero]
  rw [hf, zero_sub, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_eq_zero] at h
  exact mem_support_iff.mp hm h

end

def price (p : ℕ) (H : ℝ) (s : I × Fin m) : ℝ :=
  H * ((2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1))

lemma price_weight (p : ℕ) (H : ℝ) (e : Exps I m) :
    Finsupp.weight (price p H) e = H * shiftEn p e := by
  simp only [shiftEn, Finsupp.weight_apply, Finsupp.sum, price, nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma dev_nn [Fintype I] (p : ℕ) (D : ℝ) (e : Exps I m) :
    0 ≤ dev p D e := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma move_nonlinear [Fintype I] (D H : ℝ) (hH : 0 < H)
    (u : I × Fin m → PosPoly I m R)
    (hu : ∀ i, ((costFil k S).poly (price p H)).has (price p H i - 1) (u i - X i)) :
    Move k S p D H (aeval u).toLinearMap := by
  have hc (e f : Exps I m) : (aeval u (monomial e (1 : R))).coeff f ∈
      cost k S (H * (shiftEn p e - shiftEn p f)) := by
    let F := (costFil k S).poly (price (I := I) (m := m) p H)
    have hx (i) : F.has (price p H i) (u i) := by
      rw [← sub_add_cancel (u i) (X i)]
      exact F.add (F.weaken (hu i) (by linarith)) ((costFil k S).poly_X _ _)

    have hb := subst_monomial_cost k S _ u hx e f
    rw [price_weight, price_weight, ← mul_sub] at hb
    exact hb
  refine ⟨subst_injective k S _ u hu, ?_, ?_⟩
  · intro e f hf
    by_contra! he
    have := hc e f
    rw [cost_eq_bot (mul_neg_of_pos_of_neg hH (by linarith)), Submodule.mem_bot] at this
    exact mem_support_iff.mp hf this
  · intro e f
    refine cost_mono ?_ (hc e f)
    gcongr; linarith [dev_nn p D e, dev_nn p D f]

variable (p) [Fact p.Prime] [CharP R p] [Fintype I]

def mix (M : Matrix I I R) (u : I × Fin m → PosPoly I m R)
    (s : I × Fin m) : PosPoly I m R :=
  ∑ j, C (iterateFrobenius R p (s.2.val + 1) (M s.1 j)) * u (j, s.2)

lemma mix_mul (M N : Matrix I I R) (u : I × Fin m → PosPoly I m R) :
    mix p (M * N) u = mix p M (mix p N u) := by
  funext s
  simp only [mix, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma mix_aeval (M : Matrix I I R) (u : I × Fin m → PosPoly I m R)
    (f : PosPoly I m R) :
    aeval (mix p M u) f = aeval u (aeval (mix p M X) f) := by
  suffices aeval (R := R) (mix p M u) = (aeval u).comp (aeval (mix p M X)) by rw [this]; rfl
  ext s
  simp [mix]

open OAI.NumberTheory.ABC.Witt in
private lemma mix_energy (M : Matrix I I R) (e f : Exps I m)
    (hf : f ∈ (aeval (mix p M X) (monomial e (1 : R))).support) :
    shiftEn p f ≤ shiftEn p e := by
  unfold shiftEn
  refine Deg.aeval (Deg.monomial le_rfl) ?_ _ hf
  intro s
  refine Deg.sum fun j _ => ?_
  simpa only [zero_add] using (Deg.mul (Deg.C le_rfl) (Deg.X le_rfl))

variable [DecidableEq I]

lemma mix_one (u : I × Fin m → PosPoly I m R) : mix p 1 u = u := by
  funext s; simp [mix, Matrix.one_apply]

private lemma mix_injective (M : Matrix I I R) (hd : IsUnit M.det) :
    Function.Injective (aeval (R := R) (mix (m := m) p M X)) := by
  suffices Function.LeftInverse (aeval (mix p M⁻¹ X)) (aeval (R := R) (mix (m := m) p M X))
    from this.injective
  intro f
  rw [← mix_aeval, ← mix_mul, Matrix.mul_nonsing_inv _ hd, mix_one]
  simp

private lemma move_shear (D H : ℝ) (hH : 0 ≤ H)
    (i j : I) (hij : i ≠ j) (x : R) (hx : x ∈ cost k S H) :
    Move k S p D H
      (aeval (mix (m := m) p (Matrix.transvection i j x) X)).toLinearMap := by
  let M := Matrix.transvection i j x
  refine ⟨mix_injective p M (by rw [Matrix.det_transvection_of_ne _ _ hij]; exact isUnit_one),
    mix_energy p M, ?_⟩
  intro e f
  change (aeval (mix p M X) (monomial e (1 : R))).coeff f ∈ _
  by_cases hn : f ∈ (aeval (mix p M X) (monomial e (1 : R))).support
  swap
  · rw [mem_support_iff, not_not] at hn
    rw [hn]; exact Submodule.zero_mem _
  -- Single row tracks powers of x
  let w (s : I × Fin m) := H * (if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0)
  have ww (g) : Finsupp.weight w g = H * rowWt p i g := by
    simp only [rowWt, w, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  let F := (costFil k S).poly w
  have hu (s) : F.has (w s) (mix p M X s) := by
    have hrep : mix p M X s =
        (X s : PosPoly I m R) +
        ∑ a, C (iterateFrobenius R p (s.2.val + 1)
          ((Matrix.single i j x : Matrix I I R) s.1 a)) * X (a, s.2) := by
      simp [mix, M, Matrix.transvection, Matrix.one_apply, add_mul, Finset.sum_add_distrib]

    rw [hrep]
    refine F.add ((costFil k S).poly_X _ _) (F.sum fun a _ => ?_)
    rw [Matrix.single, Matrix.of_apply]
    split
    next he =>
      rw [iterateFrobenius_def]
      exact F.weaken
        (F.mul ((costFil k S).poly_C _ (pow_mem_cost hx _)) ((costFil k S).poly_X _ _))
        (by simp [w, ←he.1, ←he.2, Ne.symm hij, mul_comm])
    · rw [map_zero, map_zero, zero_mul]; exact F.zero
  have h := subst_monomial_cost k S w _ hu e f
  rw [ww, ww, ← mul_sub] at h
  have hd (g) : |rowWt p i g - D| ≤ dev p D (m := m) g :=
    Finset.single_le_sum (f := fun j => |rowWt p j g - D|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine cost_mono ?_ h
  exact mul_le_mul_of_nonneg_left (by
    linarith only [(abs_le.mp (hd e)).2, (abs_le.mp (hd f)).1, mix_energy p M e f hn]) hH

private def zrow (i : I) : Exps I m →+ ℤ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℤ) ^ (s.2.val + 1) else 0

omit [Fact p.Prime] [Fintype I] in
private lemma zrow_cast (i : I) (e : Exps I m) :
    (zrow p i e : ℝ) = rowWt p i e := by
  simp [zrow, rowWt, Finsupp.weight_apply, Finsupp.sum]

variable (d : I → Rˣ)

private lemma diag_monomial (e : Exps I m) :
    aeval (mix p (Matrix.diagonal (fun i => (d i : R))) X)
      (monomial e (1 : R)) = monomial e (((∏ i, d i ^ zrow p i e) : Rˣ) : R) := by
  induction e using exps_induction with
  | zero => simp
  | step e s ih =>
    have h : mix p (Matrix.diagonal (fun i => (d i : R))) X s =
        monomial (Finsupp.single s 1)
          (((∏ i, d i ^ zrow p i (Finsupp.single s 1)) : Rˣ) : R) := by
      suffices C (iterateFrobenius R p (s.2.val + 1) (d s.1)) * X s =
          monomial (Finsupp.single s 1) ((d s.1 ^ ((p : ℤ) ^ (s.2.val + 1)) : Rˣ) : R) by
        simpa [mix, Matrix.diagonal_apply, zrow, Finsupp.weight_apply, apply_ite]
      rw [iterateFrobenius_def, ← Int.natCast_pow, zpow_natCast, Units.val_pow_eq_pow_val]
      rw [X, C_mul_monomial, mul_one]
    rw [monomial_succ, map_mul, ih, aeval_X, h, monomial_mul_monomial]
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]
    simp only [map_add, zpow_add]

private lemma path_diag (D : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hd : ∀ i, (d i : R) ∈ cost k S H ∧ ((d i)⁻¹ : Rˣ).val ∈ cost k S H) :
    AdmitsPath k S p D H 1
      (mix (m := m) p (Matrix.diagonal (fun i => (d i : R))) X)
      (Matrix.diagonal (fun i => (d i : R))) := by
  let M := Matrix.diagonal (fun i => (d i : R))
  let u := ∏ i, d i
  have he : M.det = (u : R) := by simp [M, u, Units.coe_prod]
  let v : R := ((u ^ D)⁻¹ : Rˣ).val
  let t : Module.End R (PosPoly I m R) := v • (aeval (mix p M X)).toLinearMap
  have htrep (f : PosPoly I m R) : aeval (mix p M X) f = C (M.det ^ D) * t f := by
    rw [he, ← smul_eq_C_mul]
    dsimp [t]
    rw [smul_smul, show (u : R) ^ D * v = 1 from Units.mul_inv (u ^ D), one_smul]
  refine ⟨[t], le_rfl, ?_, by simpa only [List.prod_singleton] using htrep⟩
  simp only [List.mem_singleton, forall_eq]
  have htmon (e : Exps I m) :
      t (monomial e 1) = monomial e (((∏ i, d i ^ (zrow p i e - D)) : Rˣ) : R) := by
    change v • aeval (mix p M X) (monomial e (1 : R)) = _
    rw [diag_monomial, ← map_smul, smul_eq_mul, mul_comm]
    simp only [v, u, zpow_sub, zpow_natCast, Finset.prod_mul_distrib, ← Finset.prod_pow,
      Finset.prod_inv_distrib, Units.val_mul]

  classical
  constructor
  · intro f g h
    exact mix_injective p M (by rw [he]; exact u.isUnit)
      (by rw [htrep f, h, ← htrep g])
  · intro e f hf
    rw [mem_support_iff, htmon, coeff_monomial] at hf
    split at hf
    · subst f; exact le_rfl
    · exact (hf rfl).elim
  · intro e f
    rw [htmon, coeff_monomial]
    split
    swap
    · exact Submodule.zero_mem _
    subst f
    have hz (i) (z : ℤ) :
        ((d i ^ z : Rˣ) : R) ∈ cost k S (H * |(z : ℝ)|) := by
      rw [mul_comm]
      cases z with
      | ofNat n => simpa using pow_mem_cost (hd i).1 n
      | negSucc n =>
        rw [show (Int.negSucc n : ℝ) = -((n+1 : ℕ) : ℝ) by simp, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg _)]
        simpa [zpow_negSucc, ← inv_pow] using pow_mem_cost (hd i).2 (n+1)
    refine cost_mono (show H * dev p D e ≤ _ from ?_) ?_
    · rw [sub_self, add_zero]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (dev_nn p D e)) hH
    · rw [dev, Finset.mul_sum, Units.coe_prod]
      exact prod_mem_cost fun i _ => by
        simpa only [Int.cast_sub, Int.cast_natCast, zrow_cast]
          using hz i (zrow p i e - D)

private lemma path_comp (D : ℕ) (H : ℝ) (n l : ℕ) (M N : Matrix I I R)
    (u : I × Fin m → PosPoly I m R)
    (hM : AdmitsPath k S p D H n (mix (m := m) p M X) M)
    (hN : AdmitsPath k S p D H l u N) :
    AdmitsPath k S p D H (n+l) (mix p M u) (M*N) := by
  obtain ⟨q, hq, mq, eq⟩ := hM
  obtain ⟨r, hr, mr, er⟩ := hN
  refine ⟨r ++ q, by rw [List.length_append]; omega, ?_, ?_⟩
  · intro t ht; exact (List.mem_append.mp ht).elim (mr _) (mq _)
  · intro f
    rw [mix_aeval, eq, map_mul, aeval_C, er, Matrix.det_mul, mul_pow, map_mul,
      List.prod_append, Module.End.mul_apply, mul_assoc]
    rfl

/-- If u−X has strictly lower filtered degree and M is a product of small matrices, we get
a path realizing `mix M u`. -/
lemma path_of_unitriangular (D : ℕ) (b H : ℝ) (hH : 0 < H) (hb : b ≤ H)
    (u : I × Fin m → PosPoly I m R)
    (hu : ∀ i, ((costFil k S).poly (price p H)).has (price p H i - 1) (u i - X i))
    (ls : List (Matrix I I R)) (hl : ∀ G ∈ ls, SmallMatrix k S b G) :
    AdmitsPath k S p D H (ls.length+1) (mix p ls.prod u) ls.prod := by
  induction ls with
  | nil =>
    rw [List.prod_nil, mix_one]
    refine ⟨[(aeval u).toLinearMap], le_rfl, ?_, ?_⟩
    · simpa using move_nonlinear k S D H hH u hu
    · simp
  | cons G ls ih =>
    simp only [List.prod_cons, List.length_cons, mix_mul]
    rw [show ls.length + 1 + 1 = 1 + (ls.length + 1) by omega]
    simp only [List.forall_mem_cons] at hl
    refine path_comp k S p D H _ _ _ _ _ ?_ (ih hl.2)
    rcases hl.1 with ⟨d, rfl, hd⟩ | ⟨i, j, x, hij, rfl, hx⟩
    · exact path_diag k S p d D H hH.le fun i =>
        ⟨cost_mono hb (hd i).1, cost_mono hb (hd i).2⟩
    · refine ⟨[(aeval (mix p (Matrix.transvection i j x) X)).toLinearMap], le_rfl, ?_, ?_⟩
      · simpa using move_shear k S p D H hH.le i j hij x (cost_mono hb hx)
      · simp [Matrix.det_transvection_of_ne _ _ hij]

end OAI.NumberTheory.Vojta.Geometry.Jacobian
