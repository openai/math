module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Bounds
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Extraction to one bounded-degree small equation

For high index in LW. We select small factors, eliminate by discriminant,
and recurse to get a nonconstant integral equation with degree bounded
independently of the indices and scales.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc

open scoped Classical
open MvPolynomial

variable {ι R S : Type*} [CommRing R] [CommRing S]

abbrev Rest (e : ι) := {i // i ≠ e}

lemma card_rest [Finite ι] (e : ι) : Nat.card (Rest e) + 1 = Nat.card ι := by
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_option,
    Fintype.card_congr (Equiv.optionSubtypeNe e)]

/-- Extend a vector by 0 at e. -/
def extend (e : ι) (x : Rest e → R) (i : ι) : R :=
  if h : i = e then 0 else x ⟨i,h⟩

@[simp] lemma extend_eq (e : ι) (x : Rest e → R) : extend e x e = 0 := by simp [extend]

@[simp] lemma extend_coe (e : ι) (x : Rest e → R) (i : Rest e) : extend e x i = x i := by
  simp [extend, i.prop]

lemma excl_cases (e : ι) {P : ι → Prop} (he : P e) (ho : ∀ i : Rest e, P i) (i : ι) : P i := by
  by_cases h : i = e
  · exact h.symm ▸ he
  · exact ho ⟨i,h⟩

def slice (e : ι) (v : ι → ℤ) : MvPolynomial ι R →+* Polynomial (MvPolynomial (Rest e) R) :=
  ray C (extend e X) (fun i => ↑(v i))

/-- Specialization of slice to a fiber. -/
def fiber (e : ι) (v : ι → ℤ) (f : R →+* S) (x : Rest e → S) : MvPolynomial ι R →+* Polynomial S :=
  ray f (extend e x) (fun i => ↑(v i))

def point (e : ι) (v : ι → ℤ) (x : Rest e → R) (t : R) (i : ι) : R :=
  extend e x i + v i * t

variable {T : Type*} [CommRing T]
variable (e : ι) (v : ι → ℤ) (f : R →+* S) (x : Rest e → S) (p : MvPolynomial ι R)

lemma eval_fiber (t : S) :
    (fiber e v f x p).eval t = eval₂Hom f (point e v x t) p := eval_ray ..

lemma map_fiber (g : S →+* T) :
    (fiber e v f x p).map g = fiber e v (g.comp f) (g ∘ x) p := by
  unfold fiber; rw [map_ray]; congr 2
  · funext i; simp [extend]; split <;> simp
  · ext; simp

lemma fiber_map (g : S →+* T) (y : Rest e → T) :
    fiber e v g y (map f p) = fiber e v (g.comp f) y p := ray_map ..

lemma slice_eq_fiber : slice e v p = fiber e v C X p := rfl

lemma eval_slice :
    (slice e v p).map (eval₂Hom f x) = fiber e v f x p := by
  rw [slice_eq_fiber, map_fiber]; congr 2
  · ext; simp
  · ext; simp

lemma map_slice :
    (slice e v p).map (map f) = slice e v (map f p) := by
  rw [slice_eq_fiber, map_fiber, slice_eq_fiber, fiber_map]
  congr 2 <;> ext <;> simp

lemma degree_fiber :
    (fiber e v f x p).natDegree ≤ p.totalDegree := degree_ray_le ..

lemma coeff_top_fiber (p : MvPolynomial ι ℤ) :
    (fiber e v (Int.castRingHom S) x p).coeff p.totalDegree =
      ↑(eval v (homogeneousComponent p.totalDegree p)) := by
  change (ray (algebraMap ℤ S) (extend e x) ((algebraMap ℤ S) ∘ v) p).coeff p.totalDegree = _
  rw [ray_algebraMap, Shared.LinearNormalization.coeff_line_totalDegree]
  rfl

lemma degree_coeff_slice [Nontrivial R] (i : ℕ) :
    ((slice e v p).coeff i).totalDegree ≤ p.totalDegree := by
  let L : ι → MvPolynomial (Option (Rest e)) R :=
    fun j => extend e (fun k => X (R := R) (some k)) j + C (v j : R) * X none
  have : slice e v =
      (optionEquivLeft R (Rest e)).toRingEquiv.toRingHom.comp (bind₁ L).toRingHom := by
    ext : 1
    · ext : 1; simp [slice, ray_C]
    · simp [slice, ray_X, L, extend]
      split <;> simp
  rw [this, RingHom.comp_apply]
  refine (totalDegree_coeff_optionEquivLeft_le R (Rest e) (bind₁ L p) i).trans ?_
  nth_rw 1 [← Nat.mul_one p.totalDegree]
  refine totalDegree_bind₁_le (fun j => ?_) p
  dsimp [L]
  refine (totalDegree_add ..).trans (max_le ?_ ((totalDegree_mul ..).trans ?_))
  · unfold extend; split <;> simp
  · rw [totalDegree_C]; simp

def axis (e : ι) : ι → ℤ := fun i => if i = e then 1 else 0

lemma point_axis_eq (t : S) : point e (axis e) x t e = t := by simp [point, axis]

lemma point_axis_coe (t : S) (i : Rest e) : point e (axis e) x t i = x i := by simp [point, axis, i.prop]

lemma slice_axis : slice (R := R) e (axis e) =
    ((renameEquiv R (Equiv.optionSubtypeNe e).symm).trans
      (optionEquivLeft R (Rest e))).toRingEquiv.toRingHom := by
  ext : 1
  · ext : 1; simp [slice, ray_C]
  · rename_i j
    by_cases h : j = e
    · subst j; simp [slice, ray_X, axis]
    · simp [slice, ray_X, axis, h, extend, Equiv.optionSubtypeNe_symm_apply]

lemma degree_slice_axis :
    (slice e (axis e) p).natDegree = p.degreeOf e := by
  rw [slice_axis]
  change (optionEquivLeft R (Rest e) (renameEquiv R _ p)).natDegree = _
  rw [natDegree_optionEquivLeft, renameEquiv_apply]
  simpa using degreeOf_rename_of_injective (p := p) (Equiv.optionSubtypeNe e).symm.injective e

lemma prime_slice_axis (h : Prime p) : Prime (slice e (axis e) p) := by
  rw [slice_axis]; simp only [RingEquiv.toRingHom_eq_coe]
  exact (MulEquiv.prime_iff _).mpr h

lemma degree_fiber_axis :
    (fiber e (axis e) f x p).natDegree ≤ p.degreeOf e := by
  rw [← eval_slice, ← degree_slice_axis]
  exact Polynomial.natDegree_map_le

lemma degree_det {J : Type*} [DecidableEq J] [Fintype J] (M : Matrix J J (MvPolynomial ι R))
    (d : J → ℕ) (h : ∀ i j, (M i j).totalDegree ≤ d j) :
    M.det.totalDegree ≤ ∑ j, d j := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum ..).trans (Finset.sup_le ?_)
  intro σ _
  have sign (u : ℤˣ) (g : MvPolynomial ι R) : (u • g).totalDegree = g.totalDegree := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [sign]
  exact (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun _ _ => h ..)

lemma degree_resultant {p q : Polynomial (MvPolynomial ι R)} {d b : ℕ}
    (hp : ∀ i, (p.coeff i).totalDegree ≤ d) (hq : ∀ i, (q.coeff i).totalDegree ≤ b) (m n : ℕ) :
    (p.resultant q m n).totalDegree ≤ m*b + n*d := by
  unfold Polynomial.resultant
  refine (degree_det _ (Fin.addCases (fun _ => b) (fun _ => d)) ?_).trans ?_
  · intro i j
    induction j using Fin.addCases <;> simp [Polynomial.sylvester] <;>
      split <;> simp [hp,hq]
  · simp [Fin.sum_univ_add]

/-! ## Resultant with derivative -/

namespace Uni
open Polynomial

def rd (p : Polynomial R) (b : ℕ) : R := p.resultant (derivative p) b (b-1)

lemma map_rd (p : Polynomial R) (b : ℕ) : f (rd p b) = rd (p.map f) b := by
  rw [rd, rd, ← resultant_map_map, derivative_map]

lemma ne_rd [IsDomain R] [CharZero R] [UniqueFactorizationMonoid R] {p : Polynomial R}
    (hp : Irreducible p) (hd : p.natDegree ≠ 0) : rd p p.natDegree ≠ 0 := by
  let k := algebraMap R (FractionRing R)
  have hq : Irreducible (p.map k) := by
    let := UniqueFactorizationMonoid.toGCDMonoid R
    exact (hp.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.mp hp
  have he : (p.map k).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (IsFractionRing.injective ..) _
  suffices k (rd p p.natDegree) ≠ 0 from fun h => this (by rw [h, map_zero])
  rw [map_rd, ← he, rd, ← natDegree_derivative]
  apply resultant_ne_zero
  rw [hq.coprime_iff_not_dvd]
  intro hv
  exact (degree_derivative_lt hq.ne_zero).not_ge
    (degree_le_of_dvd hv (derivative_ne_zero.mpr (he.trans_ne hd)))

lemma taylor_rd {p : Polynomial ℂ} {b : ℕ} (hb : 2 ≤ b) (hp : p.natDegree ≤ b) (z : ℂ) :
    rd (taylor z p) b = rd p b := by
  unfold rd
  rcases hp.lt_or_eq with hd|rfl
  · rw [resultant_eq_zero_of_lt_lt, resultant_eq_zero_of_lt_lt] <;>
      simp only [natDegree_derivative, natDegree_taylor, hd] <;> omega
  · have h : taylor z (derivative p) = derivative (taylor z p) := by simp [taylor_apply, derivative_comp]
    rw [← h]; simpa only [natDegree_derivative, natDegree_taylor] using resultant_taylor p (derivative p) z

lemma bitdet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℝ)
    (h : ∀ i j, ‖M i j‖ ≤ bit(c i)) :
    ‖M.det‖ ≤ bit(n^2 + ∑ i, c i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  apply bitsum
  · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hn := card_d n
    apply le_trans (Nat.cast_le.mpr (Nat.factorial_le_pow n))
    rw [Nat.cast_pow, sq, ← bit_pow]
    gcongr; linarith
  · intro σ _
    have : ‖∏ i, M i (σ i)‖ ≤ bit(∑ i, c i) := bitprod fun i _ => h i (σ i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e]

lemma bitrd_aux (p : Polynomial ℂ) (b : ℕ) (c : Fin (b+(b-1)) → ℝ)
    (h : ∀ i, ∀ j ≤ (i.1 + 1), ‖p.coeff j‖ ≤ bit(c i)) :
    ‖rd p b‖ ≤ bit(8*(b:ℝ)^2 + ∑ i, c i) := by
  unfold rd resultant
  refine up (bitdet _ (fun i => c i + ((b+(b-1):ℕ):ℝ)) ?_) ?_
  · intro i j
    induction j using Fin.addCases <;> simp [sylvester] <;> split
    · rw [coeff_derivative]
      refine bitmul (h i _ (by omega)) ?_
      rename_i j _
      have : ‖((↑(i.1-j.1):ℂ) + 1)‖ ≤ bit((i.1-j.1:ℕ)) := by
        rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
        exact card_d _
      apply up this
      norm_cast; omega
    · simpa using (bit_pos _).le
    · exact up (h i _ (by omega)) (le_add_of_nonneg_right (by positivity))
    · simpa using (bit_pos _).le
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have : ((b+(b-1):ℕ):ℝ) ≤ 2*b := by exact_mod_cast (show b+(b-1) ≤ 2*b by omega)
    nlinarith

lemma bitrd {p : Polynomial ℂ} {b k : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hk : k ≤ b)
    (hu : Bound p 0 A) (hs : k ≠ 0 → ∀ j ≤ k, ‖p.coeff j‖ ≤ bit(-B)) :
    ‖rd p b‖ ≤ bit(8*b^2 + 2*b*A - k*B) := by
  refine up (bitrd_aux p b (fun i => A - if i.1 < k then B else 0) ?_) ?_
  · intro i j hj
    split
    · exact up (hs (by omega) j (by omega)) (by linarith)
    · simpa using hu.coeff j
  · rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => if i < k then B else 0),
      ← Finset.sum_filter]
    have : {i ∈ Finset.range (b+(b-1)) | i < k} = Finset.range k := by
      ext; simp; omega
    rw [this]
    simp
    have : ((b-1:ℕ):ℝ) ≤ b := Nat.cast_le.mpr (by omega)
    nlinarith

lemma bitrd0 {p : Polynomial ℂ} (b : ℕ) {A : ℝ} (hA : 0 ≤ A) (hu : Bound p 0 A) :
    ‖rd p b‖ ≤ bit(8*b^2 + 2*b*A) := by
  simpa using bitrd (B := 0) hA (Nat.zero_le b) hu (by simp)

end Uni

def elim (e : ι) (p : MvPolynomial ι ℤ) : MvPolynomial (Rest e) ℤ :=
  Uni.rd (slice e (axis e) p) (p.degreeOf e)

section
variable {p : MvPolynomial ι ℤ}

lemma ne_elim (hp : Prime p) (hd : p.degreeOf e ≠ 0) : elim e p ≠ 0 := by
  rw [elim, ← degree_slice_axis]
  exact Uni.ne_rd (prime_slice_axis e p hp).irreducible (by rwa [degree_slice_axis])

lemma eval_elim (x : Rest e → ℂ) :
    eval₂Hom ic x (elim e p) = Uni.rd (fiber e (axis e) ic x p) (p.degreeOf e) := by
  rw [elim, Uni.map_rd, eval_slice]

lemma degree_elim : (elim e p).totalDegree ≤ 2*p.totalDegree^2 := by
  apply (degree_resultant (degree_coeff_slice e (axis e) p) (b := p.totalDegree) ?_ _ _).trans
  · have hb := degreeOf_le_totalDegree p e
    have h : p.degreeOf e - 1 ≤ p.totalDegree := by omega
    nlinarith
  · intro i
    rw [Polynomial.coeff_derivative, ← Nat.cast_add_one]
    refine (totalDegree_mul ..).trans ?_
    rw [← map_natCast (C (R := ℤ)), totalDegree_C, Nat.add_zero]
    apply degree_coeff_slice

lemma Bound.axis {z : ι → ℂ} {r A : ℝ} (h : Bound ic p z r A)
    {x : Rest e → ℂ} (hx : Disc (z ∘ Subtype.val) r x) :
    Uni.Bound (Polynomial.taylor (z e) (fiber e (axis e) ic x p)) r A := by
  intro t ht
  rw [Polynomial.taylor_eval, eval_fiber]
  apply h
  refine excl_cases e ?_ ?_
  · simpa [point_axis_eq]
  · intro i; rw [point_axis_coe]; exact hx i

variable {z : ι → ℂ} {D P W : ℝ}

lemma elim_step (hd : 1000 ≤ D) (hp : 1 ≤ P) (hw : D^100*P ≤ W) (hz : Short (W/D^100) z)
    (h : Fitted D P W z p) (hbig : D^10 ≤ p.totalDegree)
    (he : (p.totalDegree : ℝ) ≤ D * p.degreeOf e) :
    ExtractIn (D^20) P W (p.totalDegree^2 : ℝ) (z ∘ Subtype.val) (elim e p) := by
  have h2 : 2 ≤ p.degreeOf e := by scl
  have hl : (p.degreeOf e : ℝ) ≤ p.totalDegree := Nat.cast_le.mpr (degreeOf_le_totalDegree ..)
  refine ⟨ne_elim e h.prime (by omega), ?_, ?_, ?_⟩
  · scl only [degree_elim e (p := p), hd]
  · intro x hx
    rw [eval_elim]
    have hu := h.unit.axis e hx
    simp only [Pi.zero_apply, Polynomial.taylor_zero] at hu
    apply up (Uni.bitrd0 _ (by scl) hu)
    scl
  · intro x hx
    rw [eval_elim, ← Uni.taylor_rd h2 (degree_fiber_axis ..) (z e)]
    have hu := (h.unit.at_short hz (by scl)).axis e (hx.mono (by scl))
    have hs := h.ball.axis e hx
    let k := ⌈p.totalDegree / D^4⌉₊
    have hk : k ≤ p.degreeOf e := by scl unfold [k]
    refine up (Uni.bitrd (B := p.totalDegree*W/D^4) (by scl) hk hu ?_) ?_
    · intro _ j hj
      exact up (hs.coeff j) (by scl unfold [k])
    · scl unfold [k]

lemma big_degree [Finite ι] (hp : 0 < p.totalDegree) (hn : (Nat.card ι : ℝ) ≤ D) :
    ∃ i, (p.totalDegree : ℝ) ≤ D * p.degreeOf i := by
  let := Fintype.ofFinite ι
  have : p.totalDegree ≤ ∑ i, p.degreeOf i := by
    rw [totalDegree_le_iff]
    intro m hm
    rw [Finsupp.degree_eq_sum]
    exact Finset.sum_le_sum fun i _ => monomial_le_degreeOf i hm
  cases isEmpty_or_nonempty ι
  · simp at this; omega
  obtain ⟨i, hi, hi'⟩ := Finset.exists_max_image Finset.univ (fun i => p.degreeOf i) Finset.univ_nonempty
  have : p.totalDegree ≤ Nat.card ι * p.degreeOf i := by
    simpa [Nat.card_eq_fintype_card] using this.trans (Finset.sum_le_sum hi')
  exact ⟨i, by scl⟩

/-! ## Extraction -/

structure Equation (D P W : ℝ) (z : ι → ℂ) (p : MvPolynomial ι ℤ) : Prop where
  pos : 0 < p.totalDegree
  degree : (p.totalDegree : ℝ) ≤ D
  unit : Small ic p (D*P)
  center : ‖eval₂Hom ic z p‖ ≤ bit(-(W/D))

lemma Equation.mono {D' : ℝ} (h : Equation D P W z p)
    (hd : 1 ≤ D) (hdd : D ≤ D') (hp : 1 ≤ P) (hw : 0 ≤ W) :
    Equation D' P W z p :=
  ⟨h.pos, h.degree.trans hdd, h.unit.mono (by scl), up h.center (by scl)⟩

lemma Equation.rename {κ : Type*} (g : ι → κ) (hg : Function.Injective g) {y : κ → ℂ}
    (h : Equation D P W (y ∘ g) p) : Equation D P W y (rename g p) := by
  refine ⟨?_, le_trans (Nat.cast_le.mpr (totalDegree_rename_le ..)) h.degree, ?_, ?_⟩
  · by_contra! hd
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
    rw [← rename_C (f := g)] at hc
    have hgc := rename_injective _ hg hc
    exact h.pos.ne' (by conv_lhs => arg 1; rw [hgc]
                        exact totalDegree_C _)
  · intro x hx
    rw [eval₂Hom_rename]
    exact h.unit _ (fun i => hx (g i))
  · rw [eval₂Hom_rename]; exact h.center

def extCost (D : ℝ) (n : ℕ) : ℝ := D ^ ((1000:ℝ)^(n+1))

lemma ext_lb (hd : 1000 ≤ D) (n : ℕ) : D^100 ≤ extCost D n := by scl unfold [extCost]

lemma ext_step (hd : 1000 ≤ D) {n k : ℕ} (h : k < n) : extCost (D^20) k ≤ extCost D n := by
  scl unfold [extCost]

lemma extract [Finite ι] {n : ℕ} {m : ℝ}
    (hd : 1000 ≤ D) (hn : Nat.card ι ≤ n) (hn' : (Nat.card ι : ℝ) ≤ D)
    (hp : 1 ≤ P) (hm : 1 ≤ m) (hw : extCost D n * P ≤ W) (hz : Short (W/extCost D n) z)
    (h : ExtractIn D P W m z p) : ∃ q, Equation (extCost D n) P W z q := by
  induction n using Nat.strong_induction_on generalizing D ι m with
  | h n ih =>
    have hc := ext_lb hd n
    obtain ⟨q,hq⟩ := fit hd hn' hp (by scl) hm (hz.mono (by scl)) h
    have hq' : 1 ≤ q.totalDegree := hq.pos
    rcases le_total (q.totalDegree : ℝ) (D^10) with hs | hb
    · exact ⟨q, hq.pos, by scl, hq.unit.mono (by scl), up hq.ball.center (by scl)⟩
    obtain ⟨i,hi⟩ := big_degree hq.pos hn'
    have he := elim_step i hd hp (W := W) (by scl) (hz.mono (by scl)) hq hb hi
    have hnr := card_rest i
    have hlt : Nat.card (Rest i) < n := by omega
    have hstep := ext_step hd hlt
    have hd' : 1000 ≤ D^20 := by scl
    have hc' := ext_lb hd' (Nat.card (Rest i))
    obtain ⟨g,hg⟩ := ih _ hlt hd' le_rfl (by scl) (by scl) (by scl)
      (fun j => up (hz j) (by scl)) he
    exact ⟨_, (hg.rename _ Subtype.val_injective).mono (by scl) hstep hp (by scl)⟩

end

end OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc
