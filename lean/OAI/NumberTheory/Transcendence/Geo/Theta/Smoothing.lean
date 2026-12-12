module

public import OAI.NumberTheory.Transcendence.Shared.Smooth
import OAI.NumberTheory.Transcendence.Deep.Et.Hensel

/-!
# Elementary smoothing along an arc

Given a solution of (separate) polynomial equations in a DVR, with derivatives
nonzero (not necessarily units), we want to realize this solution via a smooth
algebra. We use high-precision approximations from a polynomial ring in
the uniformizer, and give a constructor allowing prescription of additional
finite constant data. See `Pencil.lean` for the geometric application.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Smoothing

variable {ι R D : Type} [CommRing R] [CommRing D]

section Smooth
open MvPolynomial
variable [Fintype ι] [Algebra R D]

/-- Simultaneous solution at which the Jacobian is invertible:
factors through a smooth algebra. Compare `Hensel.exists_mv_root`. -/
lemma factor_mv [DecidableEq ι] (p : ι → MvPolynomial ι R) (x : ι → D)
    (h : ∀ i, aeval x (p i) = 0)
    (hj : IsUnit (Matrix.of fun i j => aeval x (pderiv i (p j))).det) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (y : ι → A)
      (φ : A →ₐ[R] D),
      Algebra.Smooth R A ∧ (∀ i, aeval y (p i) = 0) ∧ ∀ i, φ (y i) = x i := by
  let I := Ideal.span (Set.range p)
  let Q : Algebra.PreSubmersivePresentation R (MvPolynomial ι R ⧸ I) ι ι :=
    ⟨Algebra.Presentation.naive, id, Function.injective_id⟩
  have hI : I ≤ RingHom.ker (aeval x : MvPolynomial ι R →ₐ[R] D) :=
    Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  let f := Ideal.Quotient.liftₐ I (aeval x) (fun _ h => hI h)
  have hj' : IsUnit (f Q.jacobian) := by
    rw [Q.jacobian_eq_jacobiMatrix_det]
    change IsUnit (aeval x Q.jacobiMatrix.det)
    rw [AlgHom.map_det]
    convert hj using 3
    ext
    simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, Q]
  have := Hensel.standardSmooth_away_jacobian Q
  let A := Localization.Away Q.jacobian
  let e := (IsScalarTower.toAlgHom R (MvPolynomial ι R ⧸ I) A).comp (Ideal.Quotient.mkₐ R I)
  refine ⟨A, inferInstance, inferInstance, fun i => e (X i),
    IsLocalization.Away.liftAlgHom _ hj', inferInstance, ?_, ?_⟩
  · have he : aeval (fun i => e (X i)) = e := by ext; simp
    intro i
    rw [he]
    dsimp [e]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i)), map_zero]
  · intro i
    let t := Ideal.Quotient.mkₐ R I (X i)
    change IsLocalization.Away.lift Q.jacobian hj' (algebraMap _ A t) = x i
    calc
      _ = f t := IsLocalization.Away.lift_eq Q.jacobian hj' t
      _ = aeval x (X i) := congrArg (fun g : MvPolynomial ι R →ₐ[R] D => g (X i))
        (Ideal.Quotient.liftₐ_comp I (aeval x) (fun _ h => hI h))
      _ = x i := aeval_X x i

lemma factor_poly_unit (p : ι → Polynomial R) (x : ι → D)
    (h : ∀ i, Polynomial.aeval (x i) (p i) = 0)
    (hj : ∀ i, IsUnit (Polynomial.aeval (x i) (Polynomial.derivative (p i)))) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (y : ι → A)
      (φ : A →ₐ[R] D),
      Algebra.Smooth R A ∧ (∀ i, Polynomial.aeval (y i) (p i) = 0) ∧ ∀ i, φ (y i) = x i := by
  classical
  let q (i) : MvPolynomial ι R := Polynomial.aeval (X i) (p i)
  have e : Matrix.of (fun i j => aeval x (pderiv i (q j))) =
      Matrix.diagonal (fun i => Polynomial.aeval (x i) (Polynomial.derivative (p i))) := by
    ext i j
    simp [Matrix.diagonal_apply, q, Derivation.map_aeval, pderiv_X,
      ← Polynomial.aeval_algHom_apply]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h,h.symm]
  have hq (i) : aeval x (q i) = 0 := by simp [q, ← Polynomial.aeval_algHom_apply, h]
  obtain ⟨A,_,_,y,φ,hs,hp,hy⟩ := factor_mv q x hq (by
    rw [e, Matrix.det_diagonal]
    exact IsUnit.prod_iff.mpr (fun _ _ => hj _))
  exact ⟨A, _, _, y, φ, hs, fun i => by
    simpa [q, ← Polynomial.aeval_algHom_apply] using hp i, hy⟩

end Smooth

open Polynomial

lemma dvd_comp {p : R[X]} {x d : R} (h : p.eval x = 0)
    (hd : d ∣ (derivative p).eval x)
    {f : R[X]} (hf : C d ∣ f - C x) :
    C (d^2) ∣ p.comp f := by
  obtain ⟨c,hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add
    (p.map C) (C x) (f - C x)
  rw [derivative_map, eval_map_apply, eval_map_apply, h, map_zero, add_zero,
    add_sub_cancel, ← eval₂_eq_eval_map] at hc
  rw [comp, ← hc, _root_.map_pow]
  refine dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hf 2) c) ?_
  rw [sq]
  exact mul_dvd_mul (_root_.map_dvd C hd) hf

section
variable [Algebra R D] [IsDomain D]

def Good (p : R[X]) (x : D) : Prop :=
  aeval x p = 0 ∧ ∃ d : R, algebraMap R D d ≠ 0 ∧
    Associated (algebraMap R D d) (aeval x (derivative p)) ∧
    (∀ a, algebraMap R D (d^2) ∣ algebraMap R D a → d^2 ∣ a) ∧
    ∃ c : R, algebraMap R D d ∣ x - algebraMap R D c

lemma Good.transform {p : R[X]} {x : D} (h : Good p x) :
    ∃ (q f : R[X]) (y : D),
      aeval y q = 0 ∧ IsUnit (aeval y (derivative q)) ∧
      q ∣ p.comp f ∧ aeval y f = x := by
  obtain ⟨hp,d,hd,hder,href,c,hc⟩ := h
  let f := C d * X + C c
  let ι := algebraMap R D
  obtain ⟨q,hq⟩ : C (d^2) ∣ p.comp f := by
    suffices C (ι (d^2)) ∣ (p.comp f).map ι by
      rw [C_dvd_iff_dvd_coeff] at this ⊢
      intro i
      apply href
      simpa only [coeff_map] using this i
    rw [map_comp, _root_.map_pow]
    refine dvd_comp ((eval_map_algebraMap ..).trans hp) ?_ ?_
    · rw [derivative_map, eval_map_algebraMap]
      exact hder.dvd
    · rw [show f.map ι = C (ι d) * X + C (ι c) by simp [f], add_sub_assoc, ← map_sub]
      exact dvd_add (dvd_mul_right ..) (_root_.map_dvd C (dvd_sub_comm.mp hc))
  obtain ⟨y,hy⟩ := hc
  have he : aeval y f = x := by
    simpa [f] using (sub_eq_iff_eq_add.mp hy).symm
  refine ⟨q,f,y, ?_, ?_, ⟨_, hq.trans (mul_comm ..)⟩, he⟩
  · have := congrArg (aeval y) hq
    rw [aeval_comp, he, hp, _root_.map_mul, aeval_C, _root_.map_pow] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hd)
  · have he' := congrArg derivative hq
    rw [derivative_comp, show derivative f = C d by simp [f],
      derivative_mul, derivative_C, zero_mul, zero_add] at he'
    obtain ⟨u, hu⟩ := hder
    refine ⟨u, mul_left_cancel₀ (pow_ne_zero 2 hd) ?_⟩
    have := congrArg (aeval y) he'
    rwa [_root_.map_mul, _root_.map_mul, aeval_C, aeval_C, _root_.map_pow,
      aeval_comp, he, ← hu, ← mul_assoc, ← sq] at this

lemma factor_poly [Finite ι] (p : ι → R[X]) (x : ι → D)
    (h : ∀ i, Good (p i) (x i)) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (y : ι → A)
      (φ : A →ₐ[R] D),
      Algebra.Smooth R A ∧ (∀ i, aeval (y i) (p i) = 0) ∧ ∀ i, φ (y i) = x i := by
  choose q f v hv hd hq he using fun i => (h i).transform
  cases nonempty_fintype ι
  obtain ⟨A,_,_,w,φ,hs,hw,hφ⟩ := factor_poly_unit q v hv hd
  refine ⟨A,_,_,fun i => aeval (w i) (f i), φ, hs, ?_, ?_⟩
  · intro i
    obtain ⟨r,hr⟩ := hq i
    rw [← aeval_comp, hr, _root_.map_mul, hw, zero_mul]
  · intro i
    rw [← aeval_algHom_apply, hφ, he]

end

variable {K : Type} [Field K] [Algebra K D]

/-- DVR and parameter hypotheses in use. -/
structure Parameter (ε : D →ₐ[K] K) (t : D) : Prop where
  ne : t ≠ 0
  val : ε t = 0
  powers : ∀ x : D, x ≠ 0 → ∃ m : ℕ, Associated (t^m) x

variable {ε : D →ₐ[K] K} {t : D}

def spec (t : D) (i : R →+* K) : R[X] →+* D :=
  eval₂RingHom ((algebraMap K D).comp i) t

@[simp] lemma spec_C (i : R →+* K) (a : R) : spec t i (C a) = algebraMap K D (i a) :=
  eval₂_C ..

@[simp] lemma spec_X (i : R →+* K) : spec t i X = t := eval₂_X ..

namespace Parameter

lemma dvd (h : Parameter ε t) {x : D} (hx : ε x = 0) : t ∣ x := by
  rcases eq_or_ne x 0 with rfl | hne
  · simp
  obtain ⟨(_|m),hm⟩ := h.powers x hne
  · have hu := (hm.isUnit_iff.mp (by simp)).map ε
    rw [hx] at hu
    exact (hu.ne_zero rfl).elim
  · exact (dvd_pow_self _ (Nat.succ_ne_zero m)).trans hm.dvd

lemma approx (h : Parameter ε t) (x : D) (m : ℕ) :
    ∃ s : Set K, s.Finite ∧
      ∀ (R : Type) (_ : CommRing R) (i : R →+* K), s ⊆ Set.range i →
        ∃ c : R[X], t^m ∣ x - spec t i c := by
  induction m generalizing x with
  | zero => exact ⟨∅, Set.finite_empty, fun _ _ _ _ => ⟨0, by simp⟩⟩
  | succ m ih =>
    obtain ⟨y,hy⟩ : t ∣ x - algebraMap K D (ε x) := h.dvd (by simp)
    obtain ⟨s,hs,ih⟩ := ih y
    refine ⟨_, hs.insert (ε x), fun R _ i hi => ?_⟩
    obtain ⟨a,ha⟩ := hi (Set.mem_insert _ _)
    obtain ⟨c,hc⟩ := ih R _ i (Set.subset_insert _ _ |>.trans hi)
    refine ⟨C a + X*c, ?_⟩
    rw [_root_.map_add, _root_.map_mul, spec_C, ha, spec_X, ← sub_sub, hy,
      ← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ hc

variable [IsDomain D]

lemma reflects (h : Parameter ε t) {i : R →+* K} (hi : Function.Injective i)
    (n : ℕ) (p : R[X]) : t^n ∣ spec t i p → (X^n ∣ p) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    intro hp
    obtain ⟨q,rfl⟩ : X ∣ p := by
      have hv := _root_.map_dvd ε hp
      rw [_root_.map_mul, h.val, zero_mul, zero_dvd_iff] at hv
      have e : i.comp constantCoeff = ε.toRingHom.comp (spec t i) := by
        ext <;> simp [h.val]
      rw [X_dvd_iff]
      apply hi
      exact ((DFunLike.congr_fun e p).trans hv).trans (map_zero i).symm
    rw [_root_.map_mul, spec_X, mul_dvd_mul_iff_left h.ne] at hp
    exact mul_dvd_mul_left _ (ih _ hp)

lemma spec_injective (h : Parameter ε t) {i : R →+* K} (hi : Function.Injective i) :
    Function.Injective (spec t i) := by
  refine (injective_iff_map_eq_zero _).mpr (fun p hp => ?_)
  ext n
  have hd := h.reflects hi (n + 1) p (by rw [hp]; simp)
  rw [coeff_zero]
  exact X_pow_dvd_iff.mp hd n n.lt_succ_self

variable {B : Type} [CommRing B]

/-- Smoothing lemma. `B` controls coefficients of the equations.
The given map from `B` to `D` should be lifted to `R[X]`, with `R`
embedding into the coefficient field. We need such a lift with image of
`R` in `K` containing finitely many specified constants.
This gives a smooth `R[X]`-algebra realizing our solution. -/
lemma lift [Finite ι] (h : Parameter ε t)
    (b : B →+* D) (p : ι → B[X]) (x : ι → D)
    (hp : ∀ j, (p j).eval₂ b (x j) = 0)
    (hd : ∀ j, (derivative (p j)).eval₂ b (x j) ≠ 0) :
    ∃ s : Set K, s.Finite ∧
      ∀ (R : Type) (_ : CommRing R) (i : R →+* K) (l : B →+* R[X]),
      Function.Injective i → s ⊆ Set.range i → (spec t i).comp l = b →
        ∃ (A : Type) (_ : CommRing A) (f : R[X] →+* A) (y : ι → A) (φ : A →+* D),
          f.Smooth ∧ φ.comp f = spec t i ∧
          (∀ j, (p j).eval₂ (f.comp l) (y j) = 0) ∧ ∀ j, φ (y j) = x j := by
  choose m hm using fun j => h.powers _ (hd j)
  choose s hs ha using fun j => h.approx (x j) (m j)
  refine ⟨_, Set.finite_iUnion hs, fun R _ i l hi hr hl => ?_⟩
  let := (spec t i).toAlgebra
  change (algebraMap R[X] D).comp l = b at hl
  have hg j : Good ((p j).map l) (x j) := by
    constructor
    · rw [aeval_def, eval₂_map, hl, hp]
    · refine ⟨X ^ m j, ?_⟩
      rw [derivative_map, aeval_def, eval₂_map, hl, ← pow_mul]
      rw [show algebraMap R[X] D = spec t i from rfl,
        _root_.map_pow, _root_.map_pow, spec_X]
      exact ⟨pow_ne_zero _ h.ne, hm j, h.reflects hi _, ha j R _ i
        ((Set.subset_iUnion s j).trans hr)⟩
  obtain ⟨A,_,_,y,φ,hf,hp,hφ⟩ := factor_poly _ x hg
  refine ⟨A, _, algebraMap _ _, y, φ.toRingHom, RingHom.smooth_algebraMap.mpr hf,
    φ.comp_algebraMap, fun j => ?_, hφ⟩
  rw [← eval₂_map]
  exact hp j

end Parameter

/-- Finite constant data can be put in a smooth algebra. -/
lemma constants [Algebra ℚ R] [IsNoetherianRing R] [IsDomain R]
    {f : R →+* K} (hf : Function.Injective f) {s : Set K} (hs : s.Finite) :
    ∃ (A : Type) (_ : CommRing A) (g : R →+* A) (i : A →+* K),
      g.Smooth ∧ i.comp g = f ∧ Function.Injective i ∧ s ⊆ Set.range i := by
  let := f.toAlgebra
  let B := Algebra.adjoin R s
  have : Algebra.FiniteType R B :=
    B.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨s, hs, rfl⟩)
  have := Algebra.FinitePresentation.of_finiteType.mp this
  let : Algebra ℚ B := Algebra.compHom _ (algebraMap ℚ R)
  obtain ⟨p,hp⟩ := nonempty_smoothLocus (R := R) (S := B)
    (fun _ _ h => hf (congrArg Subtype.val h))
  have : Algebra.IsSmoothAt R p.asIdeal := hp
  obtain ⟨x,hx,hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R p.asIdeal
  let A := Localization.Away x
  have hx' : IsUnit (B.val x) :=
    isUnit_iff_ne_zero.mpr fun h => hx (by rw [show x = 0 from Subtype.ext h]; simp)
  let i : A →ₐ[R] K := IsLocalization.Away.liftAlgHom _ hx'
  refine ⟨A, _, algebraMap _ _, i.toRingHom, RingHom.smooth_algebraMap.mpr hs, i.comp_algebraMap,
    ?_, fun x hx => ⟨algebraMap B A ⟨x,Algebra.subset_adjoin hx⟩, by simp [i]⟩⟩
  refine IsLocalization.injective_of_map_algebraMap_zero (M := .powers x) _ _ (fun z hz => ?_)
  have hz' : z = 0 := Subtype.ext (by simpa [i] using hz)
  simp [hz']

attribute [local instance] Polynomial.algebra in
lemma smooth_map {S : Type} [CommRing S] {f : R →+* S} (h : f.Smooth) :
    (mapRingHom f).Smooth := by
  let := f.toAlgebra
  change (mapRingHom (algebraMap R S)).Smooth
  rw [← Polynomial.algebraMap_def]
  exact RingHom.Smooth.isStableUnderBaseChange R S _ _ h

end OAI.NumberTheory.Transcendence.Smoothing
