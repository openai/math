module

public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Orbit
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.CoeffsSubring

/-!
# Eliminating a variable or a coefficient field

* `eliminate_root`: suppose that `A(x,Y)` is not the zero polynomial and has
  root `y`. Then `Q(x,y)` is a root of some `R(x,T)` with the same nondegeneracy.
  We quantify the cost, which importantly does not charge coefficient-field degree
  to polynomial degree.
* `eliminate_coeff`: `Q(x)`, for `Q` with coefficients algebraic, satisfies
  an integer equation in the same sense. This time coefficient-field degree
  contributes to degree.
-/

@[expose] public section
noncomputable section
set_option maxSynthPendingDepth 4

namespace OAI.NumberTheory.Transcendence.Arith.Elim

open MvPolynomial

variable {ι κ : Type*}

def snoc {X : Type*} (x : ι → X) (y : X) : Option ι → X := fun i ↦ i.elim y x

section Eval

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- Partial evaluation at x, leaving the last variable free. -/
def atTuple (x : ι → K) : MvPolynomial (Option ι) R →ₐ[R] Polynomial K :=
  aeval (snoc (Polynomial.C ∘ x) Polynomial.X)

/-- `y` is a root of `A(x,Y)`, with the specialized polynomial nonzero. -/
def Holds (x : ι → K) (A : MvPolynomial (Option ι) R) (y : K) : Prop :=
  atTuple x A ≠ 0 ∧ (atTuple x A).IsRoot y


variable (x : ι → K) (f : MvPolynomial (Option ι) R)

lemma atTuple_eq_map :
    atTuple x f = (optionEquivLeft R ι f).map (aeval x).toRingHom := by
  suffices atTuple x = (Polynomial.mapAlgHom (aeval x)).comp (optionEquivLeft R ι).toAlgHom
    from DFunLike.congr_fun this f
  apply algHom_ext
  rintro (_|i) <;> simp [atTuple, snoc]

lemma coeff_atTuple (i : ℕ) :
    (atTuple x f).coeff i = aeval x ((optionEquivLeft R ι f).coeff i) := by
  rw [atTuple_eq_map, Polynomial.coeff_map]; rfl

lemma natDegree_atTuple :
    (atTuple x f).natDegree ≤ f.totalDegree := by
  rw [atTuple_eq_map]
  refine Polynomial.natDegree_map_le.trans ?_
  rw [natDegree_optionEquivLeft]
  exact degreeOf_le_totalDegree _ _

lemma eval_atTuple (y : K) :
    (atTuple x f).eval y = aeval (snoc x y) f := by
  let φ := (Polynomial.aeval (R := K) y).restrictScalars R
  change φ (atTuple x f) = _
  rw [atTuple, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  cases i <;> simp [snoc, φ]

lemma atTuple_rename (r : ι → κ) (z : κ → K) :
    atTuple z (rename (Option.map r) f) = atTuple (z ∘ r) f := by
  rw [atTuple, aeval_rename, atTuple]
  congr 2
  funext i
  cases i <;> rfl

lemma atTuple_rename_some (g : MvPolynomial ι R) :
    atTuple x (rename some g) = Polynomial.C (aeval x g) := by
  rw [atTuple, aeval_rename]
  let φ := IsScalarTower.toAlgHom R K (Polynomial K)
  change _ = φ (aeval x g)
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

lemma holds_rename (r : ι → κ) (z : κ → K) (y : K) :
    Holds z (rename (Option.map r) f) y ↔ Holds (z ∘ r) f y := by
  rw [Holds, atTuple_rename]; rfl

lemma atTuple_map (S : Type*) [CommRing S] [Algebra R S] [Algebra S K]
    [IsScalarTower R S K] :
    atTuple x (map (algebraMap R S) f) = atTuple x f :=
  aeval_map_algebraMap ..

lemma holds_embed {L : Type*} [Field L] [Algebra R L] (σ : K →ₐ[R] L) (y : K) :
    Holds (σ ∘ x) f (σ y) ↔ Holds x f y := by
  have he : atTuple (σ ∘ x) f = (atTuple x f).map σ.toRingHom := by
    ext i
    rw [coeff_atTuple, Polynomial.coeff_map, coeff_atTuple, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, ← AlgHom.comp_apply, comp_aeval]
    rfl
  change Holds _ _ (σ.toRingHom y) ↔ _
  rw [Holds, he, Polynomial.IsRoot, Polynomial.eval_map_apply σ.toRingHom y]
  simp [Holds, Polynomial.IsRoot]

lemma exists_holds_of_ring {y : K}
    (hy : IsAlgebraic (Algebra.adjoin R (Set.range x)) y) :
    ∃ A : MvPolynomial (Option ι) R, Holds x A y := by
  let B := Algebra.adjoin R (Set.range x)
  obtain ⟨p, hp, h⟩ := hy
  have hl : p.map (algebraMap B K) ∈ Polynomial.lifts (aeval (R := R) x).toRingHom := by
    refine (Polynomial.lifts_iff_coeff_lifts _).mpr fun i ↦ ?_
    rw [Polynomial.coeff_map]
    have hm : algebraMap B K (p.coeff i) ∈ (aeval (R := R) x).range := by
      rw [aeval_range]
      exact (p.coeff i).property
    exact hm
  obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_set_range _).mp hl
  refine ⟨(optionEquivLeft R ι).symm q, ?_⟩
  rw [Holds, atTuple_eq_map, AlgEquiv.apply_symm_apply, hq, Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]
  refine ⟨?_, h⟩
  rw [Ne, Polynomial.map_eq_zero_iff (show Function.Injective (algebraMap B K)
    from Subtype.val_injective)]
  exact hp

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma exists_holds {F : Type*} [Field F] [Algebra F K] {y : K}
    (hy : IsAlgebraic (IntermediateField.adjoin F (Set.range x)) y) :
    ∃ A : MvPolynomial (Option ι) F, Holds x A y :=
  exists_holds_of_ring x (hy.restrictScalars _)

end Eval

/-! ## Resultant -/

/-- Resultant in the last variable; the degrees are supplied as parameters. -/
def resultant {F : Type*} [CommRing F] (m n : ℕ) (f g : MvPolynomial (Option ι) F) :
    MvPolynomial ι F :=
  Polynomial.resultant (optionEquivLeft F ι f) (optionEquivLeft F ι g) m n

lemma aeval_resultant {F K : Type*} [CommRing F] [Field K] [Algebra F K]
    (x : ι → K) (m n : ℕ) (f g : MvPolynomial (Option ι) F) :
    aeval x (resultant m n f g) =
      Polynomial.resultant (atTuple x f) (atTuple x g) m n := by
  rw [atTuple_eq_map, atTuple_eq_map, Polynomial.resultant_map_map]
  rfl

private lemma sylvester_induction {R : Type*} [Semiring R] {p : R → Prop}
    {f g : Polynomial R} {m n : ℕ}
    (pz : p 0) (pf : ∀ k, p (f.coeff k)) (pg : ∀ k, p (g.coeff k))
    (i j : Fin (m + n)) : p (Polynomial.sylvester f g m n i j) := by
  induction j using Fin.addCases
  · rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split
    · apply pg
    · exact pz
  · rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split
    · apply pf
    · exact pz

open Real
variable {F K : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

lemma mvSize_resultant [Finite ι] {f g : MvPolynomial (Option ι) F} {d e e' h h' : ℝ}
    (hf : MvSize d e h f) (hg : MvSize d e' h' g) (m n : ℕ) :
    MvSize ((m + n) * d) (e * e')
      (((m : ℝ) + n)^2 + (m + n) * (Nat.card ι * d + (h + h'))) (resultant m n f g) := by
  let x := Sum.elim f.coeff g.coeff
  have hx := finiteRange_sumElim (finiteRange_mvCoeff f) (finiteRange_mvCoeff g)
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans hf.deg
  let A := Polynomial.sylvester (optionEquivLeft F ι f) (optionEquivLeft F ι g) m n
  have hdA : ∀ i j, (A i j).totalDegree ≤ d :=
    sylvester_induction (p := fun a ↦ totalDegree a ≤ d)
      (by simpa) (fun k ↦ (hf.optionCoeff k).deg) (fun k ↦ (hg.optionCoeff k).deg)
  have hxA : ∀ i j k, coeff k (A i j) ∈ insert 0 (Set.range x) := by
    refine sylvester_induction (p := fun a ↦ ∀ k, coeff k a ∈ insert 0 (Set.range x))
      (by simp) ?_ ?_
    · exact fun _ _ ↦ .inr ⟨.inl _, (optionEquivLeft_coeff_coeff ..).symm⟩
    · exact fun _ _ ↦ .inr ⟨.inr _, (optionEquivLeft_coeff_coeff ..).symm⟩
  have b := mvSize_det hx hd hdA hxA
  rw [Fintype.card_fin, Nat.cast_add] at b
  refine b.mono le_rfl ?_ ?_
  · refine (Nat.cast_le.mpr (jointDegree_sumElim_le ..)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul hf.extDeg hg.extDeg (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans hf.extDeg)
  · gcongr
    exact (affineHeight_sumElim_le (finiteRange_mvCoeff f) (finiteRange_mvCoeff g)).trans
      (add_le_add hf.height hg.height)

variable [Finite ι] {d e h : ℝ}

omit [Finite ι] in
lemma var_sub {Q : MvPolynomial ι F} (hQ : MvSize d e h Q) (hd : 1 ≤ d)
    (hh : 1 ≤ h) (i : ι) :
    MvSize d e (2 * h) (X i - Q) := by
  refine (((MvSize.var i).mono hd le_rfl le_rfl).sub hQ).mono le_rfl (one_mul _).le ?_
  have : log 2 ≤ 2 - 1 := log_le_sub_one_of_pos (by norm_num)
  linarith

private lemma resultant_cost {s c : ℝ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (hs0 : 0 ≤ s) (hs : s ≤ 2 * d) (hc : c ≤ d) :
    s * d ≤ d ^ 6 ∧ s ^ 2 + s * (c * d + (h + 2 * h)) ≤ d ^ 6 * h := by
  have hd1 : 1 ≤ d := one_le_two.trans hd
  have hs' : s ≤ d ^ 2 := by
    rw [sq]
    exact hs.trans (mul_le_mul_of_nonneg_right hd (by positivity))
  have hd2 : 3 ≤ d ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hd 2)
  constructor
  · refine (mul_le_mul_of_nonneg_right hs' (by positivity)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ hd1 (by decide)
  have hu : c * d ≤ d ^ 2 * h :=
    (mul_le_mul_of_nonneg_right hc (by positivity)).trans (by
      rw [sq]
      exact le_mul_of_one_le_right (by positivity) hh)
  have hv : h + 2 * h ≤ d ^ 2 * h := by
    rw [show h + 2 * h = 3 * h by ring]
    gcongr
  calc
    _ ≤ (d ^ 2)^2 * h + d ^ 2 * (d ^ 2 * h + d ^ 2 * h) := add_le_add
      ((pow_le_pow_left₀ hs0 hs' 2).trans (le_mul_of_one_le_right (by positivity) hh))
      ((mul_le_mul_of_nonneg_left (add_le_add hu hv) hs0).trans
        (mul_le_mul_of_nonneg_right hs' (by positivity)))
    _ = 3 * (d ^ 4 * h) := by ring
    _ ≤ d ^ 2 * (d ^ 4 * h) := by gcongr
    _ = _ := by ring

private lemma card_le (hd : Nat.card ι + (2 : ℝ) ≤ d) : Nat.card (Option ι) ≤ d := by
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    ← Nat.card_eq_fintype_card]
  exact (add_le_add le_rfl one_le_two).trans hd

section Root

variable [Field K] [Algebra F K]

omit [Finite ι] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
private lemma holds_resultant [IsAlgClosed K] {A Q : MvPolynomial (Option ι) F}
    {x : ι → K} {y : K} (hy : Holds x A y)
    {f g : MvPolynomial (Option (Option ι)) F}
    (hf : f = rename (Option.map some) A)
    (hg : g = X (some none) - rename (Option.map some) Q) :
    Holds x (resultant (atTuple x A).natDegree g.totalDegree f g)
      (aeval (snoc x y) Q) := by
  classical
  let p := atTuple x A
  let R := resultant p.natDegree g.totalDegree f g
  have hp : p ≠ 0 := hy.1
  have test (t : K) :
      (atTuple x R).eval t = 0 ↔ ∃ z ∈ p.roots, t = aeval (snoc x z) Q := by
    have hf' : atTuple (snoc x t) f = p := by rw [hf, atTuple_rename]; rfl
    have hg' (z) : (atTuple (snoc x t) g).eval z = t - aeval (snoc x z) Q := by
      rw [eval_atTuple, hg, map_sub, aeval_X, aeval_rename]
      have he : snoc (snoc x t) z ∘ (Option.map some) = snoc x z :=
        funext (by rintro (_ | i) <;> rfl)
      rw [he]
      rfl
    unfold R
    rw [eval_atTuple, aeval_resultant, hf',
      Polynomial.resultant_eq_prod_eval _ _ _ (natDegree_atTuple _ _) (IsAlgClosed.splits _),
      mul_eq_zero_iff_left (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hp)),
      Multiset.prod_eq_zero_iff, Multiset.mem_map]
    simp only [hg', sub_eq_zero]
  constructor
  · change atTuple x R ≠ 0
    obtain ⟨t, ht⟩ := (p.roots.toFinset.finite_toSet.image
      (fun z ↦ aeval (snoc x z) Q)).exists_notMem
    intro h
    obtain ⟨z, hz, he⟩ := (test t).mp (by rw [h, Polynomial.eval_zero])
    exact ht ⟨z, Multiset.mem_toFinset.mpr hz, he.symm⟩
  · exact (test _).mpr ⟨y, (Polynomial.mem_roots hp).mpr hy.2, rfl⟩

private lemma eliminate_root_aux [IsAlgClosed K] {A Q : MvPolynomial (Option ι) F}
    {x : ι → K} {y : K} (hy : Holds x A y)
    (hd : Nat.card ι + (2 : ℝ) ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h)
    (hA : MvSize d e h A) (hQ : MvSize d e h Q) :
    ∃ R : MvPolynomial (Option ι) F,
      MvSize (d^6) (e^6) (d^6 * h) R ∧ Holds x R (aeval (snoc x y) Q) := by
  have hd2 : 2 ≤ d := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hd
  have hin := Option.map_injective (@Option.some_injective ι)
  let g := X (some none) - rename (Option.map some) Q
  have hg : MvSize d e (2 * h) g :=
    var_sub (hQ.rename hin) (one_le_two.trans hd2) hh _
  have hs : (atTuple x A).natDegree + (g.totalDegree : ℝ) ≤ 2 * d := by
    rw [two_mul]
    exact add_le_add ((Nat.cast_le.mpr (natDegree_atTuple ..)).trans hA.deg) hg.deg
  have hc := card_le hd
  obtain ⟨hd', hh'⟩ := resultant_cost hd2 hh (by positivity) hs hc
  refine ⟨_, (mvSize_resultant (hA.rename hin) hg ..).mono hd' ?_ hh', holds_resultant hy rfl rfl⟩
  rw [← sq]
  exact pow_le_pow_right₀ he (by decide)

/-- Eliminate a root choice. Degree, coefficient-field degree grow by
fixed powers, and height by a fixed power-of-degree factor. -/
lemma eliminate_root {A Q : MvPolynomial (Option ι) F} {x : ι → K} {y : K}
    (hy : Holds x A y)
    (hd : Nat.card ι + (2 : ℝ) ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h)
    (hA : MvSize d e h A) (hQ : MvSize d e h Q) :
    ∃ R : MvPolynomial (Option ι) F,
      MvSize (d^6) (e^6) (d^6 * h) R ∧ Holds x R (aeval (snoc x y) Q) := by
  let σ := IsScalarTower.toAlgHom F K (AlgebraicClosure K)
  obtain ⟨R, hb, hR⟩ := eliminate_root_aux ((holds_embed _ _ σ _).mpr hy) hd he hh hA hQ
  refine ⟨R, hb, (holds_embed _ _ σ _).mp ?_⟩
  rw [← AlgHom.comp_apply, comp_aeval,
    show (fun i ↦ σ (snoc x y i)) = snoc (σ ∘ x) (σ y) from
      funext (by rintro (_ | i) <;> rfl)]
  exact hR

end Root

/-! ## Norm -/

omit [Finite ι] [Algebra.IsAlgebraic ℚ F] in
/-- Norm polynomial: product of all conjugates. -/
lemma exists_norm_poly [Normal ℚ F] (f : MvPolynomial ι F) :
    ∃ R : MvPolynomial ι ℚ, ∃ s : Finset (MvPolynomial ι F),
      s.card = jointDegree f.coeff ∧
      (∀ g, g ∈ s ↔ ∃ σ : Gal(F/ℚ), map (σ : F →+* F) f = g) ∧
      map (algebraMap ℚ F) R = ∏ g ∈ s, g := by
  have : IsGalois ℚ F := ⟨⟩
  let t := Set.range (fun σ : Gal(F/ℚ) ↦ map (σ : F →+* F) f)
  have ht : t.ncard = jointDegree f.coeff := by
    rw [← ncard_conjugateTuples]
    refine Set.ncard_congr (fun g _ ↦ g.coeff) ?_ ?_ ?_
    · rintro _ ⟨σ, rfl⟩
      exact ⟨σ, funext fun i ↦ (coeff_map (σ : F →+* F) f i).symm⟩
    · intro a b _ _ h
      exact MvPolynomial.ext a b (congrFun h)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨_, ⟨σ, rfl⟩, funext fun _ ↦ coeff_map ..⟩
  have ht' : t.Finite := Set.finite_of_ncard_pos
    (by rw [ht]; exact jointDegree_pos (finiteRange_mvCoeff f))
  let s := ht'.toFinset
  have hs (σ : Gal(F/ℚ)) (g) (hg : g ∈ s) : map (σ : F →+* F) g ∈ s := by
    rw [Set.Finite.mem_toFinset] at hg ⊢
    obtain ⟨τ, rfl⟩ := hg
    exact ⟨σ * τ, (map_map (τ : F →+* F) (σ : F →+* F) f).symm⟩
  let N := ∏ g ∈ s, g
  have hN (σ : Gal(F/ℚ)) : map (σ : F →+* F) N = N := by
    unfold N
    rw [map_prod]
    refine Finset.prod_bij' (fun g _ ↦ map (σ : F →+* F) g)
      (fun g _ ↦ map (σ.symm : F →+* F) g) (hs _) (hs _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro g _
      ext i
      rw [coeff_map, coeff_map]
      exact σ.symm_apply_apply _
    · intro g _
      ext i
      rw [coeff_map, coeff_map]
      exact σ.apply_symm_apply _
  have hm : N ∈ (map (algebraMap ℚ F)).range := by
    rw [range_map_eq_coeffsSubring]
    intro i
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦ ?_
    calc
      _ = coeff i (map (σ : F →+* F) N) := (coeff_map ..).symm
      _ = _ := by rw [hN]
  obtain ⟨R, hR⟩ := hm
  rw [Set.ncard_eq_toFinset_card t ht'] at ht
  exact ⟨R, s, ht, fun _ ↦ Set.Finite.mem_toFinset _, hR⟩

variable [Field K] [CharZero K]

omit [Finite ι] in
private lemma holds_clear {x : ι → K} {y : K} {f : MvPolynomial (Option ι) ℚ}
    (hf : Holds x f y)
    (hd : f.totalDegree ≤ d) (hh : affineHeight f.coeff ≤ h) :
    ∃ R, IntMvSize d h R ∧ Holds x R y := by
  obtain ⟨D, hD, -, R, hb, hR⟩ := intMvSize_clear hd hh
  refine ⟨R, hb, ?_⟩
  have ha : atTuple x R = D * atTuple x f := by
    change map (algebraMap ℤ ℚ) R = _ at hR
    rw [← atTuple_map x R ℚ, hR, map_mul, map_natCast, map_natCast]
  rw [Holds, ha]
  constructor
  · exact mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') hf.1
  · rw [Polynomial.IsRoot, Polynomial.eval_mul, hf.2, mul_zero]

omit [Algebra.IsAlgebraic ℚ F] in
private lemma eliminate_coeff_aux [Normal ℚ F] [Algebra F K]
    {Q : MvPolynomial ι F} (x : ι → K)
    (hd : Nat.card ι + (2 : ℝ) ≤ d) (hh : 1 ≤ h) (hQ : MvSize d d h Q) :
    ∃ R, IntMvSize (d^6) (d^6 * h) R ∧ Holds x R (aeval x Q) := by
  have hd2 : 2 ≤ d := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hd
  let f := X none - rename some Q
  have hf : MvSize d d (2 * h) f :=
    var_sub (hQ.rename (Option.some_injective _)) (one_le_two.trans hd2) hh _
  obtain ⟨R, s, hc, hs, he⟩ := exists_norm_poly f
  have hmem : f ∈ s := (hs f).mpr ⟨1, map_id f⟩
  have hr : Holds x R (aeval x Q) := by
    have spec (P : MvPolynomial ι F) :
        atTuple x (X none - rename some P) = Polynomial.X - Polynomial.C (aeval x P) := by
      rw [map_sub, atTuple_rename_some, atTuple, aeval_X]
      rfl
    rw [Holds, ← atTuple_map x R F, he, map_prod]
    constructor
    · refine Finset.prod_ne_zero_iff.mpr fun g hg ↦ ?_
      obtain ⟨σ, rfl⟩ := (hs g).mp hg
      unfold f
      rw [map_sub, map_X, map_rename, spec]
      exact Polynomial.X_sub_C_ne_zero _
    · rw [Polynomial.IsRoot, Polynomial.eval_prod]
      refine Finset.prod_eq_zero hmem ?_
      rw [spec Q, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  have hb (g) (hg : g ∈ s) : MvSize d d (h + 2 * h) g := by
    obtain ⟨σ, rfl⟩ := (hs g).mp hg
    exact ((mvSize_map_iff _).mpr hf).mono le_rfl le_rfl (le_add_of_nonneg_left (by positivity))
  have hx : s.card ≤ 2 * d := by
    rw [hc]
    exact hf.extDeg.trans (le_mul_of_one_le_left (by positivity) one_le_two)
  obtain ⟨hd', hh'⟩ := resultant_cost hd2 hh (by positivity) hx (card_le hd)
  refine holds_clear hr ?_ ?_
  · rw [← totalDegree_map_of_injective (algebraMap ℚ F).injective R, he]
    exact (cast_totalDegree_prod_le (fun g hg ↦ (hb g hg).deg)).trans hd'
  · have eqm : affineHeight (map (algebraMap ℚ F) R).coeff = affineHeight R.coeff := by
      simp_rw [coeff_map, affineHeight_map]
    rw [← eqm, he]
    exact (affineHeight_mvCoeff_prod_le' (fun g hg ↦ (hb g hg).deg)
      (fun g hg ↦ (hb g hg).height)).trans
      ((le_add_of_nonneg_left (sq_nonneg _)).trans hh')

/-- Eliminate algebraic coefficients by taking a norm. No algebraic closure
assumption is made on either the coefficient field or the ambient field. -/
lemma eliminate_coeff [Algebra F K] {Q : MvPolynomial ι F} (x : ι → K)
    (hd : Nat.card ι + (2 : ℝ) ≤ d) (hh : 1 ≤ h) (hQ : MvSize d d h Q) :
    ∃ R, IntMvSize (d^6) (d^6 * h) R ∧ Holds x R (aeval x Q) := by
  let E := AlgebraicClosure F
  let L := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans (S := F) ..
  have : IsAlgClosure ℚ E := ⟨inferInstance, this⟩
  let v : E →ₐ[F] L := IsAlgClosed.lift
  let := v.toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq (fun z ↦ (v.commutes z).symm)
  let σ := IsScalarTower.toAlgHom F K L
  obtain ⟨R, hb, hR⟩ := eliminate_coeff_aux (σ ∘ x) hd hh
    ((mvSize_map_iff (algebraMap F E)).mpr hQ)
  refine ⟨R, hb, (holds_embed _ _ (σ.restrictScalars ℤ) _).mp ?_⟩
  change Holds (σ ∘ x) R (σ _)
  rw [← AlgHom.comp_apply, comp_aeval]
  rwa [aeval_map_algebraMap] at hR

end OAI.NumberTheory.Transcendence.Arith.Elim
