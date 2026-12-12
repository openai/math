module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ProductInequalities
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ScalarBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ScaleArithmetic
import OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Bounds
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Sum

/-!
# Proofs on Mahler and Gel'fond inequalities; factors

This builds on the proof of the return bounds. Reusing/adapting
particularly OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.PolyBounds (IX):
includes e.g. a sum-of-log-sup bound on polydisks
already (single radius; `sum_sharp`) and a
related factor choice (`fit`).
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights

open Filter MvPolynomial Real MahlerSampling MeasureTheory
open MahlerSampling.ArchMahlerLaws
open OAI.NumberTheory.Transcendence.PeriodRelations.Specialization

variable {σ : Type}

section Arch

variable [ArchMahlerLaws]

private lemma single_var (P : MvPolynomial Unit ℂ) (m : Unit →₀ ℕ) {D : ℕ}
    (hd : P.totalDegree ≤ D) (h : coeff m P ≠ 0) :
    log ‖coeff m P‖ ≤ arch P + D * log 2 := by
  let p := uniqueAlgEquiv ℂ Unit P
  have hp : p ≠ 0 := (map_ne_zero_iff _ (uniqueAlgEquiv ℂ Unit).injective).mpr
    (fun hz => by simp [hz] at h)
  have d : p.natDegree ≤ D := by
    have hs : Finsupp.single default p.natDegree ∈ P.support := by
      rw [mem_support_iff, ← coeff_uniqueAlgEquiv]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp
    simpa using (degree_le_totalDegree hs).trans hd
  have e : p.coeff (m ()) = coeff m P := by
    rw [coeff_uniqueAlgEquiv, show Finsupp.single default (m ()) = m from
      DFunLike.ext _ _ fun | () => Finsupp.single_eq_same]
  rw [log_le_iff_le_exp (norm_pos_iff.mpr h), ← e, arch_uni, exp_add, exp_nat_mul,
    exp_log (by norm_num), mul_comm]
  apply (p.norm_coeff_le_choose_mul_mahlerMeasure (m ())).trans
  rw [Polynomial.mahlerMeasure, ite_eq_left hp]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) d)

private lemma last_var [Fintype σ] (P : MvPolynomial (Unit ⊕ σ) ℂ) (m : Unit →₀ ℕ)
    (h : coeff m (sumAlgEquiv ℂ Unit σ P) ≠ 0) :
    arch (coeff m (sumAlgEquiv ℂ Unit σ P)) ≤ arch P + P.totalDegree * log 2 := by
  -- as in OAI.NumberTheory.PadicHodge.Mahler.Basic
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let Q := sumAlgEquiv ℂ Unit σ P
  rw [arch_eq]
  apply le_trans (integral_mono_ae (integrable_log _)
    ((integrable_arch Q).add (integrable_const (P.totalDegree * log 2))) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_arch Q) (integrable_const _), integral_arch]
    simp [Q]
  · filter_upwards [ae_ne h] with θ hθ
    rw [← coeff_map] at hθ ⊢
    exact single_var _ m ((Polydisc.degree_map_le ..).trans (totalDegree_sumAlgEquiv_le _)) hθ

variable [Fintype σ]

private lemma every (P : MvPolynomial σ ℂ) :
    coeffMax P ≤ 2 ^ (P.totalDegree * Fintype.card σ) * exp (arch P) := by
  rw [coeffMax_le]
  generalize hk : Fintype.card σ = k
  induction k generalizing σ with
  | zero =>
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp hk
    intro m
    simpa using coeff_le_exp_arch (P := P) m 0
      (fun _ _ he => (he (Subsingleton.elim ..)).elim)
  | succ k ih =>
    let e : σ ≃ Unit ⊕ Fin k := Fintype.equivOfCardEq (by simp [hk, add_comm])
    intro m
    have ed : (rename e P).totalDegree = P.totalDegree := totalDegree_renameEquiv e P
    rw [← coeff_rename_mapDomain e e.injective, ← arch_rename e.injective P, ← ed]
    generalize rename e P = Q
    induction m.mapDomain e using Finsupp.induction_sumElim with
    | sumElim a b =>
      change ‖coeff (a.sumElim b) Q‖ ≤ _
      rw [← coeff_coeff_sumAlgEquiv]
      by_cases h : coeff a (sumAlgEquiv ℂ Unit (Fin k) Q) = 0
      · rw [h]
        change ‖(0 : ℂ)‖ ≤ _
        rw [norm_zero]
        positivity
      refine (ih _ (Fintype.card_fin _) b).trans ?_
      apply le_trans (mul_le_mul
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul_right k
          (totalDegree_coeff_sumAlgEquiv_le a Q)))
        (exp_le_exp.mpr (last_var Q a h)) (exp_pos _).le (by positivity))
      rw [exp_add, exp_nat_mul, exp_log (by norm_num), Nat.mul_succ, pow_add]
      exact le_of_eq (by ring)

private lemma unit_est (disks : Disks) (P : MvPolynomial σ ℂ) (h : P ≠ 0) :
    |log (coeffMax P) - arch P| ≤ 2 * Fintype.card σ * P.totalDegree ∧
    |log (peak 0 1 P) - arch P| ≤ 2 * Fintype.card σ * P.totalDegree := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have c := coeffMax_pos h
  have d := disks.arch (0 : σ → ℂ) 1 (fun _ => zero_lt_one)
  have p := d.pos P h
  have l := d.lub_closed P
  have h₁ := Real.log_le_log c (every P)
  rw [Real.log_mul (by positivity) (by positivity), log_pow, Nat.cast_mul, log_exp] at h₁
  have h₃ : arch P ≤ log (peak 0 1 P) :=
    (le_log_iff_exp_le p).mpr (exp_arch_le h fun θ =>
      l.1 ⟨_, fun i _ => by simp [phase], rfl⟩)
  let b := log (coeffMax P) / log 2
  have e : (2 : ℝ)^b = coeffMax P := rpow_logb (by norm_num) (by norm_num) c
  have h₄ : peak 0 1 P ≤ 2 ^ ((Nat.card σ : ℝ) * P.totalDegree + b) := by
    apply l.2
    rintro _ ⟨z, hz, rfl⟩
    apply Polydisc.small_of_coeff (f := RingHom.id ℂ) (fun m => by rw [e]; exact le_coeffMax P m)
    intro i
    simpa using hz i (Set.mem_univ i)
  have h₅ := Real.log_le_log p h₄
  rw [log_rpow (by norm_num), Nat.card_eq_fintype_card, add_mul,
    div_mul_cancel₀ _ h₂.ne'] at h₅
  have n : 0 ≤ (Fintype.card σ : ℝ) * P.totalDegree := by positivity
  have h₆ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) n
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [n, h₁, h₃, h₅, h₆]

private lemma arch_prod {ι : Type} (f : ι → MvPolynomial σ ℂ) (hf : ∀ i, f i ≠ 0)
    (t : Finset ι) :
    arch (∏ i ∈ t, f i) = ∑ i ∈ t, arch (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using arch_C (ι := σ) 1
  | @insert _ _ h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h,
      arch_mul (hf _) (Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)), ih]

private lemma near {N : MvPolynomial σ ℂ → ℝ}
    (hn : ∀ P, P ≠ 0 → |log (N P) - arch P| ≤ 2 * Fintype.card σ * P.totalDegree) :
    NearMul N := by
  rintro ι _ f _ h rfl
  have hf := fun i => Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
  have a := hn _ h
  rw [arch_prod _ hf] at a
  have c := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hn _ (hf i))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Polydisc.degree_prod f hf] at c
  exact (abs_sub_le _ _ _).trans ((add_le_add a ((abs_sub_comm ..).trans_le c)).trans
    (le_of_eq (by ring)))

private lemma peak_near (disks : Disks) (a : σ → ℂ) (r : σ → ℝ) (hr : ∀ i, 0 < r i) :
    NearMul (peak a r) := by
  let A (i : σ) : MvPolynomial σ ℂ := C (a i) + X i * C (r i : ℂ)
  let φ (z : σ → ℂ) : σ → ℂ := fun i => a i + z i * r i
  have ev P z : eval z (bind₁ A P) = eval (φ z) P := by
    change eval₂Hom (RingHom.id _) z (bind₁ A P) = eval₂Hom (RingHom.id _) (φ z) P
    rw [eval₂Hom_bind₁]
    simp [A, φ]
  have im : roomClosed a r = φ '' roomClosed 0 1 := by
    apply Set.Subset.antisymm
    · intro z hz
      refine ⟨fun i => (z i - a i) / r i, fun i hi => ?_, ?_⟩
      · simpa [norm_div, abs_of_pos (hr i), div_le_one (hr i), dist_eq_norm_sub] using hz i hi
      · ext1 i
        exact (congrArg (a i + ·) (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr i).ne'))).trans
          (add_sub_cancel ..)
    · rintro _ ⟨z, hz, rfl⟩ i hi
      have : ‖z i‖ ≤ 1 := by simpa using hz i hi
      simpa [φ, dist_eq_norm_sub, norm_mul, abs_of_pos (hr i)] using
        mul_le_mul_of_nonneg_right this (hr i).le
  have pk P : peak a r P = peak 0 1 (bind₁ A P) := by
    simp [peak, readings, im, Set.image_image, ev]
  intro ι _ f P h eq
  simp_rw [pk]
  have nz : bind₁ A P ≠ 0 := by
    intro hz
    have h' := (disks.arch a r hr).pos P h
    rw [pk, hz] at h'
    apply h'.not_ge
    apply ((disks.arch 0 1 (fun _ => zero_lt_one)).lub_closed _).2
    rintro _ ⟨_, -, rfl⟩
    simp
  refine (near (fun Q h => (unit_est disks Q h).2) _ _ nz ((congrArg _ eq).trans
    (map_prod (bind₁ A) f Finset.univ))).trans ?_
  have hd (i) : (A i).totalDegree ≤ 1 :=
    (totalDegree_add ..).trans (max_le (by simp) ((totalDegree_mul ..).trans (by simp)))
  gcongr
  simpa using totalDegree_bind₁_le hd P

end Arch

private lemma coeffMax_C (c : ℤ) : coeffMax (C c : MvPolynomial σ ℤ) = ‖c‖ := by
  classical
  refine le_antisymm (coeffMax_le.mpr fun m => ?_) (by
    simpa only [coeff_C, ite_true] using le_coeffMax (σ := σ) (C c) 0)
  rw [coeff_C]
  split <;> simp

public theorem Products.of_prerequisites [ArchMahlerLaws] (disks : Disks) : Products := by
  intro σ _
  have hc : NearMul (σ := σ) coeffMax := near fun _ h => (unit_est disks _ h).1
  refine ⟨last_var, every, unit_est disks, hc, peak_near disks, ?_⟩
  intro ι _ c f P h eq
  let g (i : Option ι) := Option.elim i (C c) f
  have eq' : P = ∏ i, g i := by rw [Fintype.prod_option]; exact eq
  let m := MvPolynomial.map (σ := σ) (Int.castRingHom ℂ)
  have cmp Q : coeffMax (m Q) = coeffMax Q := by
    simp [coeffMax, m, coeff_map, Int.norm_eq_abs]
  have t := hc _ (m P)
    ((map_ne_zero_iff _ (map_injective _ Int.cast_injective)).mpr h)
    ((congrArg m eq').trans (map_prod m g Finset.univ))
  rw [Fintype.sum_option] at t
  simp only [g, cmp, Option.elim, coeffMax_C] at t
  rw [abs_sub_comm] at t
  apply le_trans (sub_le_iff_le_add'.mp (abs_le.mp t).2)
  gcongr
  exact Polydisc.degree_map_le ..

section Factors

variable {P : MvPolynomial σ ℤ}

private lemma prim_iff (h : Irreducible P) :
    Primitive P ↔ 0 < P.totalDegree := by
  constructor
  · intro hp
    by_contra! hz
    have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
    have hc := hp _ ((C_dvd_iff_dvd_coeff ..).mp (dvd_of_eq e.symm))
    apply h.not_isUnit
    rw [e]
    exact hc.map C
  · intro hd c hc
    obtain ⟨q, e⟩ := (C_dvd_iff_dvd_coeff ..).mpr hc
    rcases (irreducible_iff.mp h).2 e with h|⟨u, rfl⟩
    · simpa only [constantCoeff_C] using h.map constantCoeff
    · rw [e] at hd
      have d := hd.trans_le (totalDegree_mul ..)
      rw [totalDegree_C, Polydisc.unit_degree, add_zero] at d
      exact (lt_irrefl _ d).elim

private lemma splits_int (h : P ≠ 0) : Nonempty (Split P) := by
  obtain ⟨n, q, e, -, irr⟩ := Polydisc.factors P h
  let A (i : Fin n) := 0 < (q i).totalDegree
  have hq (i : Subtype A) := (irr i.1 i.2).irreducible
  classical
  refine ⟨{ ι := Subtype A
            f := fun i => q i
            prim := fun i => (prim_iff (hq i)).mpr i.2
            irr := hq
            c := ∏ i : {i // ¬ A i}, (q i).coeff 0
            eq := ?_ }⟩
  rw [e, map_prod, mul_comm, ← Fintype.prod_subtype_mul_prod_subtype A q]
  congr 1
  exact Finset.prod_congr rfl fun i _ =>
    totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos i.2)

private lemma counts (h : P ≠ 0) (t : Split P) :
    t.c ≠ 0 ∧ Fintype.card t.ι ≤ P.totalDegree ∧ ∀ i, t.f i ∣ P := by
  have ne : C t.c * ∏ i, t.f i ≠ 0 := t.eq ▸ h
  have hc := left_ne_zero_of_mul ne
  refine ⟨fun a => hc (by rw [a, map_zero]), ?_, fun i => ?_⟩
  · apply le_of_le_of_eq _ (congrArg totalDegree t.eq.symm)
    rw [totalDegree_mul_of_isDomain hc (right_ne_zero_of_mul ne),
      Polydisc.degree_prod _ (fun i => (t.irr i).ne_zero), totalDegree_C, zero_add]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Nat.succ_le_of_lt ((prim_iff (t.irr i)).mp (t.prim i))
  · exact dvd_trans (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _) (dvd_of_eq t.eq.symm)

variable [Fintype σ]

private lemma low (prod : Products) (s : Stage) (P : ℕ → MvPolynomial σ ℤ)
    (hz : ∀ n, P n ≠ 0) (hl : s.Little (fun n => weight (P n))) :
    ∃ u : ℕ → ℝ, s.Little u ∧ ∀ n, ∀ Q, Q ∣ P n → weight Q ≤ u n := by
  refine ⟨_, hl.add ((s.little_const (4 * (Fintype.card σ : ℝ))).mul
    ((little_weight_iff P).mp hl).1), ?_⟩
  rintro n Q ⟨R, e⟩
  have h := (prod σ).integer 1 (fun i : Bool => bif i then Q else R) (P n) (hz n)
    (by simp [e])
  simp at h
  have ne : Q * R ≠ 0 := e ▸ hz n
  have d : Q.totalDegree ≤ (P n).totalDegree := by
    rw [e, totalDegree_mul_of_isDomain (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)]
    omega
  unfold weight
  linarith [coeff_log_nonneg R, (Nat.cast_le (α := ℝ)).mpr d]

variable {F : Type} [NormedField F] {s : Stage}

-- A degree-zero relation in the last variable falls back to the previous tuple.
omit [Fintype σ] in
private lemma eventual_deg {a : σ → F} (ha : Crisp s a) {z : F} {P}
    (h : Haze s (fun i => Option.elim i z a) P) :
    ∀ᶠ n in atTop, 0 < degT (P n) := by
  obtain ⟨κ, hk, ha⟩ := ha
  filter_upwards [ha, h.little _ hk, h.faint.lt (sub_lt_self 1 hk)] with n ha hl hv
  by_contra! hh
  let Q := (optionEquivLeft ℤ σ (P n)).coeff 0
  have e : optionEquivLeft ℤ σ (P n) = Polynomial.C Q :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hh)
  have e' : P n = rename some Q := by
    apply (optionEquivLeft ℤ σ).injective
    rw [e]
    generalize Q = R
    induction R using MvPolynomial.induction_on with
    | C => simp
    | add _ _ ih ih' => rw [map_add, map_add, map_add, ih, ih']
    | mul_X _ _ ih => rw [map_mul, map_mul, map_mul, ih]; simp
  have ne : Q ≠ 0 := fun hz => h.nz n (by rw [e', hz, map_zero])
  rw [e', aeval_rename] at hv
  apply hv.not_ge
  apply le_of_lt
  apply ha Q ne
  rw [sizeBound_iff]
  apply le_trans _ ((le_abs_self _).trans hl)
  refine add_le_add (by exact_mod_cast totalDegree_coeff_optionEquivLeft_le _ _ (P n) 0)
    (Real.log_le_log (coeffMax_pos ne) (coeffMax_le.mpr fun m => ?_))
  rw [optionEquivLeft_coeff_coeff]
  exact le_coeffMax ..

private lemma choose_hit (prod : Products)
    (lower : ∀ {z : ℤ} {M : ℝ}, z ≠ 0 → ‖z‖ ≤ exp M → exp (-M) ≤ ‖(z : F)‖)
    {b : σ → F} {P} (h : Haze s b P) (t : (n : ℕ) → Split (P n)) :
    ∃ Q, Haze s b Q ∧ ∀ᶠ n in atTop, Q n ∈ Set.range (t n).f := by
  have counts' n := counts (h.nz n) (t n)
  obtain ⟨u, hu, hu'⟩ := low prod s P h.nz h.little
  have ex (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      ∀ᶠ n in atTop, ∃ i, ‖aeval b ((t n).f i)‖ ≤ exp (-(s.k n ^ x)) := by
    obtain ⟨y, hxy, hy⟩ := exists_between hx.2
    filter_upwards [(hu.add hu) _ (sub_pos.mpr hxy), h.faint.lt hy] with n hu₂ hv
    obtain ⟨hc, hcount, -⟩ := counts' n
    have he : aeval b (P n) = (t n).c * ∏ i, aeval b ((t n).f i) := by
      calc
        _ = _ := congrArg _ (t n).eq
        _ = _ := by rw [map_mul, map_prod, aeval_C]; simp
    have wc := hu' n _ (dvd_trans (dvd_mul_right _ _) (dvd_of_eq (t n).eq.symm))
    rw [weight, totalDegree_C, Nat.cast_zero, zero_add, coeffMax_C] at wc
    have lo := lower hc ((log_le_iff_le_exp (norm_pos_iff.mpr hc)).mp wc)
    have cnt : (Fintype.card (t n).ι : ℝ) ≤ u n :=
      ((Nat.cast_le.mpr hcount).trans (degree_le_weight _)).trans (hu' n _ (dvd_refl _))
    have ux := one_le_rpow (s.one_lt n).le hx.1.le
    by_contra! hi
    rw [he, norm_mul, norm_prod] at hv
    apply hv.not_ge
    refine le_trans ?_ (mul_le_mul lo (Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
      fun i _ => (hi i).le) (Finset.prod_nonneg fun _ _ => (exp_pos _).le) (norm_nonneg _))
    rw [Finset.prod_const, Finset.card_univ, ← exp_nat_mul, ← exp_add, exp_le_exp]
    have ht : (u n + u n) * s.k n ^ x ≤ s.k n ^ y :=
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hu₂) (zero_le_one.trans ux)).trans
        (by rw [← rpow_add (s.pos n), sub_add_cancel])
    have : 0 ≤ u n := (Nat.cast_nonneg _).trans cnt
    nlinarith only [this, ht, ux, cnt]
  have pick n : ∃ Q, Q ∣ P n ∧ ∀ i, Q ∈ Set.range (t n).f ∧
      ‖aeval b Q‖ ≤ ‖aeval b ((t n).f i)‖ := by
    rcases isEmpty_or_nonempty (t n).ι with h'|h'
    · exact ⟨_, dvd_refl _, isEmptyElim⟩
    · obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ
        (fun i => ‖aeval b ((t n).f i)‖) Finset.univ_nonempty
      exact ⟨_, (counts' n).2.2 j, fun i => ⟨Set.mem_range_self _, hj i (Finset.mem_univ _)⟩⟩
  choose Q hq hq' using pick
  refine ⟨Q, ⟨fun n => ne_zero_of_dvd_ne_zero (h.nz n) (hq n), hu.of_le ?_, ?_⟩, ?_⟩
  · exact Eventually.of_forall fun n =>
      (Real.norm_of_nonneg (weight_nonneg _)).trans_le (hu' n _ (hq n))
  · exact fun x hx => (ex x hx).mono fun n ⟨i, hi⟩ => (hq' n i).2.trans hi
  · exact (ex (1/2) (by constructor <;> norm_num)).mono fun n ⟨i, _⟩ => (hq' n i).1

end Factors

public theorem Replace.of_prerequisites (products : Products) (dichotomy : Dichotomy) :
    Replace where
  primitive h h' := by
    rw [degT, natDegree_optionEquivLeft] at h'
    exact (prim_iff h).mpr (h'.trans_le (degreeOf_le_totalDegree ..))
  split := splits_int
  count := counts
  low := Heights.low products
  arch := fun _ _ ha _ =>
    ⟨fun h => eventual_deg ha h, fun h => choose_hit products (cast_liouville (p := none)) h⟩
  padic p _ := fun _ _ ha _ =>
    ⟨fun h => eventual_deg ((dichotomy.padic p _ _).iff_avoids.mpr ha) h, fun h =>
       choose_hit products (cast_liouville (p := some ⟨p, Fact.out⟩)) h⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights
