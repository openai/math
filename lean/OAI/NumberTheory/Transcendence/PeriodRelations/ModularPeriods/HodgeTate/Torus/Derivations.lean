module

public import OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.HodgeTate.Torus.PowerSeries
public import Mathlib.RingTheory.Etale.Kaehler

/-! # Formal differentiation of bounded series and germs

For HT Gaussian comparison. `δ` is differentiation with respect to log X.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.HodgeTate.Torus

open Arith.Local

variable {w : ℕ} {p : Nat.Primes}

section

open KaehlerDifferential
open TensorProduct

theorem extends_frac {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (T : Type*) [CommRing T] [Algebra S T] [IsFractionRing S T]
    [Algebra R T] [IsScalarTower R S T] (d : Derivation R S S) :
    ∃ d' : Derivation R T T, ∀ s, d' (algebraMap S T s) = algebraMap S T (d s) := by
  have : Algebra.FormallyEtale S T := .of_isLocalization (nonZeroDivisors S)
  refine ⟨(show Ω[T⁄R] →ₗ[T] T from
    (((Algebra.linearMap S T).comp d.liftKaehlerDifferential).liftBaseChange T).comp
      (tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap
    ).compDer (D R T), fun s => ?_⟩
  simp [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

end

section

variable {σ R : Type*} [CommRing R]

open MvPowerSeries

def eulerLinear (i : σ) : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R where
  toFun f d := (d i : R) * f d
  map_add' f g := by funext d; exact mul_add _ _ _
  map_smul' c f := by funext d; exact mul_left_comm _ _ _

lemma coeff_eulerLinear (i : σ) (f : MvPowerSeries σ R) (d) :
    coeff d (eulerLinear i f) = d i * coeff d f := rfl

def euler (i : σ) : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) :=
  .mk' (eulerLinear i) (fun f g => by
    classical
    ext d
    rw [smul_eq_mul, smul_eq_mul, mul_comm g, map_add, coeff_eulerLinear, coeff_mul,
      coeff_mul, coeff_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [coeff_eulerLinear, coeff_eulerLinear, ← Finset.mem_antidiagonal.mp ha,
      Finsupp.add_apply, Nat.cast_add]
    ring)

@[simp] lemma coeff_euler (i : σ) (f : MvPowerSeries σ R) (d) :
    coeff d (euler i f) = d i * coeff d f := rfl

end

namespace PS

open MvPowerSeries
variable (i : Fin (w + 1))

lemma coeff_euler_le (f : Series w p) (d) :
    ‖coeff d (euler i f)‖ ≤ ‖coeff d f‖ := by
  rw [coeff_euler, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)

def δFun (f : PS w p) : PS w p :=
  ofSeries (euler i f.series) (by
    obtain ⟨_,F,hF,h⟩ := f.isGood
    refine ⟨⟨‖f‖, fun d => (coeff_euler_le i f.series d).trans (f.coeff_le d)⟩,
      F,hF,fun d => ?_⟩
    rw [coeff_euler]
    exact mul_mem (natCast_mem _ _) (h d))

@[simp] lemma series_δFun (f : PS w p) :
    series (δFun i f) = euler i f.series := rfl

def δ : Derivation (Qpbar p) (PS w p) (PS w p) where
  toFun := δFun i
  map_add' _ _ := series_injective (by simp)
  map_smul' _ _ := series_injective (by simp)
  map_one_eq_zero' := series_injective (by simp)
  leibniz' _ _ := series_injective (by simp)

@[simp] lemma series_δ (f : PS w p) :
    series (δ i f) = euler i f.series := rfl

lemma norm_δ (f : PS w p) : ‖δ i f‖ ≤ ‖f‖ :=
  bound _ fun d => (coeff_euler_le i f.series d).trans (f.coeff_le d)

@[simp] lemma δ_X (j) :
    δ i (X j : PS w p) = if i = j then X j else 0 := by
  ext d
  simp only [series_δ, series_X, coeff_euler, coeff_X]

  split_ifs with hd hij hij
  · simp [hd, hij, coeff_X]
  · simp [hd, Ne.symm hij]
  · simp [coeff_X, hd]
  · simp

end PS

variable (i : Fin (w+1))

def δ : Derivation (Qpbar p) (Germ w p) (Germ w p) :=
  (extends_frac _ (PS.δ i)).choose

@[simp] lemma δ_germ (f : PS w p) :
    δ i f.germ = (PS.δ i f).germ :=
  (extends_frac (Germ w p) (PS.δ i)).choose_spec f

@[simp] lemma δ_X (j) :
    δ i (Germ.X j : Germ w p) = if i = j then Germ.X j else 0 := by
  simp [Germ.X, apply_ite PS.germ]

lemma norm_δ (x : Germ w p) : ‖δ i x‖ ≤ ‖x‖ := by
  obtain ⟨f,g,hg,rfl⟩ := Germ.exists_div x
  rw [Derivation.leibniz_div, smul_eq_mul, inv_pow, ← div_eq_inv_mul, smul_eq_mul, smul_eq_mul,
    mul_comm g.germ, norm_div, norm_pow, PS.norm_germ, δ_germ, δ_germ,
    norm_div, PS.norm_germ, PS.norm_germ]
  have h := norm_pos_iff.mpr hg
  rw [div_le_iff₀ (pow_pos h _), sq, ← mul_assoc, div_mul_cancel₀ _ h.ne']
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  simp only [norm_neg, norm_mul, PS.norm_germ]
  refine max_le ?_ ?_
  · exact mul_le_mul_of_nonneg_right (f.norm_δ i) h.le
  · exact mul_le_mul_of_nonneg_left (g.norm_δ i) (norm_nonneg _)

variable {R : Type*} [Field R]

def formalδ : Derivation R (Formal w R) (Formal w R) :=
  (extends_frac _ (euler i)).choose

@[simp] lemma formalδ_formalBase (f : MvPowerSeries (Fin (w+1)) R) :
    formalδ i (formalBase f) = formalBase (euler i f) := by
  unfold formalδ formalBase
  exact (extends_frac (Formal w R) (euler i)).choose_spec f

lemma toFormal_δ (ρ : Qpbar p →+* R) (x : Germ w p) :
    toFormal ρ (δ i x) = formalδ i (toFormal ρ x) := by
  have ha (f : PS w p) :
      toFormal ρ (δ i f.germ) = formalδ i (toFormal ρ f.germ) := by
    simp only [δ_germ, toFormal_germ, PS.series_δ, formalδ_formalBase]
    congr 1
    ext
    simp
  obtain ⟨f,g,-,rfl⟩ := Germ.exists_div x
  simp only [map_div₀, Derivation.leibniz_div, smul_eq_mul, map_mul, map_pow, map_inv₀, map_sub,
    ha]

/-! ## Diagonal series -/

section

open MvPowerSeries
variable {A B : Type*} [CommRing A] [CommRing B]

def diagonal : ℕ →+ Multi w where
  toFun n := Finsupp.equivFunOnFinite.symm (fun _ => n)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] lemma diagonal_apply (n : ℕ) (i : Fin (w+1)) : diagonal n i = n := by
  simp [diagonal]

lemma diagonal_injective : Function.Injective (diagonal (w := w)) := fun _ _ h => by
  simpa using congrArg (fun d : Multi w => d 0) h

def diagFn (w : ℕ) (f : PowerSeries A) : MvPowerSeries (Fin (w+1)) A :=
  fun d => if d = diagonal (d 0) then PowerSeries.coeff (d 0) f else 0

lemma coeff_diagFn (d : Multi w) (f : PowerSeries A) :
    coeff d (diagFn w f) = if d = diagonal (d 0) then PowerSeries.coeff (d 0) f else 0 := rfl

lemma diagFn_monomial (n : ℕ) (a : A) :
    diagFn w (PowerSeries.monomial n a) = monomial (diagonal n) a := by
  ext d
  by_cases h : d = diagonal n
  · simp [h, coeff_diagFn]
  · rw [coeff_diagFn, coeff_monomial, PowerSeries.coeff_monomial, ite_eq_right h]
    split
    · rw [ite_eq_right]; exact fun h' => h (by rwa [← h'])
    · rfl

def diag (w : ℕ) : PowerSeries A →+* MvPowerSeries (Fin (w+1)) A where
  toFun := diagFn w
  map_zero' := by ext; simp [coeff_diagFn]
  map_add' f g := by ext; simp only [coeff_diagFn, map_add]; split <;> simp
  map_one' := by simpa using (diagFn_monomial (w := w) 0 (1 : A))
  map_mul' f g := by
    ext d
    rw [coeff_diagFn, coeff_mul]
    split
    next h =>
      rw [PowerSeries.coeff_mul]
      apply Finset.sum_of_injOn (Prod.map diagonal diagonal)
      · exact (Prod.map_injective.mpr ⟨diagonal_injective,diagonal_injective⟩).injOn
      · intro a ha
        apply Finset.mem_antidiagonal.mpr
        rw [Prod.map_fst, Prod.map_snd, ← map_add, Finset.mem_antidiagonal.mp ha]
        exact h.symm
      · rintro ⟨a,b⟩ hab hn
        rw [coeff_diagFn, coeff_diagFn]
        split_ifs with ha hb
        · refine (hn ⟨(a 0,b 0), Finset.mem_antidiagonal.mpr ?_, Prod.ext ha.symm hb.symm⟩).elim
          rw [← Finset.mem_antidiagonal.mp hab]; rfl
        all_goals simp
      · simp [coeff_diagFn]
    next h =>
      symm
      apply Finset.sum_eq_zero
      intro ab hab
      rw [coeff_diagFn, coeff_diagFn]
      split_ifs with ha hb
      · exfalso
        apply h
        rw [← Finset.mem_antidiagonal.mp hab, Finsupp.add_apply, map_add, ← ha, ← hb]
      all_goals simp

lemma coeff_diag (f : PowerSeries A) (d : Multi w) :
    coeff d (diag w f) = if d = diagonal (d 0) then PowerSeries.coeff (d 0) f else 0 := rfl

@[simp] lemma coeff_diag_diagonal (f : PowerSeries A) (n : ℕ) :
    coeff (diagonal n) (diag w f) = PowerSeries.coeff n f := by
  simp [coeff_diag]

lemma diag_map (φ : A →+* B) (f : PowerSeries A) :
    diag w (f.map φ) = MvPowerSeries.map φ (diag w f) := by
  ext
  rw [coeff_diag, coeff_map, coeff_diag]; split <;> simp

lemma monomial_one (d : Multi w) :
    monomial d 1 = ∏ i, (X i : MvPowerSeries _ A)^d i := by
  simpa [Finsupp.prod_fintype] using monomial_eq d (fun _ => (1 : A))

@[simp] lemma diag_X : diag w (PowerSeries.X : PowerSeries A) = ∏ i, X i := by
  have hx : (PowerSeries.X : PowerSeries A) = PowerSeries.monomial 1 1 := by
    ext; rw [PowerSeries.coeff_X, PowerSeries.coeff_monomial]
  change diagFn w _ = _
  rw [hx]
  simpa [monomial_one] using diagFn_monomial (w := w) 1 (1 : A)

@[simp] lemma diag_C (a : A) : diag w (PowerSeries.C a) = C a := by
  change diagFn w _ = _
  rw [← PowerSeries.monomial_zero_eq_C_apply, diagFn_monomial, map_zero]
  rfl

def IsBoundedSeries (f : PowerSeries (Qpbar p)) :=
  (∃ r, ∀ n, ‖PowerSeries.coeff n f‖ ≤ r) ∧
  ∃ F : SubfieldOfConstants p, Module.Finite ℚ_[p.val] F ∧
    ∀ n, PowerSeries.coeff n f ∈ F

lemma good_diag (f : PowerSeries (Qpbar p)) :
    Good (diag w f) ↔ IsBoundedSeries f := by
  constructor
  · rintro ⟨⟨r,hr⟩,F,hF,h⟩
    exact ⟨⟨r,fun n => by simpa using hr (diagonal n)⟩,F,hF,
      fun n => by simpa using h (diagonal n)⟩
  · rintro ⟨⟨r,hr⟩,F,hF,h⟩
    refine ⟨⟨r,fun d => ?_⟩,F,hF,fun d => ?_⟩
    · rw [coeff_diag]; split
      · exact hr _
      · simpa using (norm_nonneg _).trans (hr 0)
    · rw [coeff_diag]; split
      · exact h _
      · exact zero_mem _

lemma norm_ps_diag_le (f : PS w p) {g : PowerSeries (Qpbar p)} (h : f.series = diag w g)
    {r : ℝ} (hb : ∀ n, ‖PowerSeries.coeff n g‖ ≤ r) : ‖f‖ ≤ r := by
  apply PS.bound
  intro d
  rw [h, coeff_diag]
  split
  · exact hb _
  · simpa using (norm_nonneg _).trans (hb 0)

end

def boundedSeries (p : Nat.Primes) : Subring (PowerSeries (Qpbar p)) :=
  (good 0 p).toSubring.comap (diag 0)

lemma mem_boundedSeries (f : PowerSeries (Qpbar p)) :
    f ∈ boundedSeries p ↔ IsBoundedSeries f :=
  good_diag f

def diagBounded (w : ℕ) : boundedSeries p →+* PS w p :=
  show boundedSeries p →+* (good w p) from
    ((diag w).comp (boundedSeries p).subtype).codRestrict (good w p) (fun f =>
      (good_diag _).mpr ((mem_boundedSeries _).mp f.property))

@[simp] lemma series_diagBounded (f : boundedSeries p) :
    PS.series (diagBounded w f) = diag w f.val := rfl

structure CoeffRing (A : Type*) [CommRing A] (p : Nat.Primes) where
  φ : A →+* Qpbar p
  bound : ∀ a, ‖φ a‖ ≤ 1
  finite : ∃ F : SubfieldOfConstants p, Module.Finite ℚ_[p.val] F ∧ ∀ a, φ a ∈ F

namespace CoeffRing

variable {A : Type*} [CommRing A] (c : CoeffRing A p)

theorem univ_bounded (f : PowerSeries A) :
    PowerSeries.map c.φ f ∈ boundedSeries p := by
  obtain ⟨F,hF,h⟩ := c.finite
  exact (mem_boundedSeries _).mpr ⟨⟨1, fun _ => by rw [PowerSeries.coeff_map]; apply c.bound⟩,
    F,hF,fun _ => by rw [PowerSeries.coeff_map]; apply h⟩

def diagMap : PowerSeries A →+* PS w p :=
  (diagBounded w).comp ((PowerSeries.map c.φ).codRestrict _ c.univ_bounded)

@[simp] lemma series_diagMap (f : PowerSeries A) :
    PS.series (c.diagMap f : PS w p) = diag w (PowerSeries.map c.φ f) := rfl

lemma norm_diagMap (f : PowerSeries A) : ‖(c.diagMap f : PS w p)‖ ≤ 1 :=
  norm_ps_diag_le _ (c.series_diagMap f) (fun _ => by rw [PowerSeries.coeff_map]; apply c.bound)

open MvPowerSeries

lemma mv_good (f : MvPowerSeries (Fin (w+1)) A) :
    Good (MvPowerSeries.map c.φ f) := by
  obtain ⟨F,hF,h⟩ := c.finite
  exact ⟨⟨1, fun _ => by rw [coeff_map]; apply c.bound⟩,
    F,hF,fun _ => by rw [coeff_map]; apply h⟩

def mvMap : MvPowerSeries (Fin (w+1)) A →+* PS w p :=
  (MvPowerSeries.map c.φ).codRestrict (good w p) c.mv_good

@[simp] lemma series_mvMap (f : MvPowerSeries (Fin (w+1)) A) :
    PS.series (c.mvMap f) = MvPowerSeries.map c.φ f := rfl

lemma norm_mvMap (f : MvPowerSeries (Fin (w+1)) A) : ‖c.mvMap f‖ ≤ 1 :=
  PS.bound _ (fun _ => by rw [series_mvMap, coeff_map]; apply c.bound)

end CoeffRing
