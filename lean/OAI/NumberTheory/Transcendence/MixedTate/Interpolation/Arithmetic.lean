module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Degree
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Arithmetic interpolation: the coefficient grid

Here we formalize the last step of arithmetic interpolation, after (what will
be) its main incidence argument. Roughly, incidence gives us that a polynomial
vanishes on the label pairs formed from each finite family of admissible
triples of coefficients, *up to one common translate*. Here we deduce the
desired unrestricted vanishing.

The arithmetic idea is to use triples of the form
`(a^t, a+c, c^t)` for coprime (a, c), t varying. From a finite t-grid
we catch the leading term in direction ([a] - [c], -[c]). When c is
supported at a single prime, we can exploit affine linearity in the second
variable and sweep out the entire first input while holding the second input
-[c] fixed.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open NumberField
open scoped Matrix

/-- Slots 0,1 are the numerator slots; 2 the denominator slot.
Incidence is A₀ + A₁ + A₂ = 0 (so we use denominator -A₂). -/
abbrev Row := Fin 3

variable {F : Type} [Field F]

structure Admissible (c : Row → 𝓞 F) : Prop where
  ne : ∀ i, c i ≠ 0
  cop : Pairwise fun i j => IsCoprime (c i) (c j)
  /-- Ensures positivity of local factors. -/
  sol {R : Type} [CommRing R] [Finite R] (φ : 𝓞 F →+* R) :
    ∃ u : Row → R, (∀ i, IsUnit (u i)) ∧ ∑ i, φ (c i) * u i = 0

/-! ### Producing admissible triples -/

section
variable {R : Type} [CommRing R] [Finite R]

-- In a finite ring, x is a unit multiple of x^(k+1) modulo nilpotents.
private theorem unit_pow_mod_nil (x : R) (k : ℕ) :
    ∃ u, IsUnit u ∧ IsNilpotent (x - x^(k+1) * u) := by
  rcases k with _ | k
  · exact ⟨1,isUnit_one, by simp⟩
  have h : ∃ i j : ℕ, i < j ∧ x^(i+1) = x^(j+1) := by
    obtain ⟨i,j,hne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => x^(i+1))
    exact hne.lt_or_gt.elim (fun h => ⟨_,_,h,e⟩) (fun h => ⟨_,_,h,e.symm⟩)
  obtain ⟨i,j,hij,e⟩ := h
  let w := 1 - x^(j-i)
  let z := x^(k+1) + w
  have ann : x^(i+1) * w = 0 := by
    dsimp [w]
    rw [mul_sub, mul_one, ← pow_add, show i+1+(j-i)=j+1 by omega, e, sub_self]
  have hz : IsCoprime z x := by
    rw [show z = (x^(k+1) - x^(j-i)) + 1 by dsimp [z,w]; ring]
    exact IsCoprime.add_one_left_of_dvd
      (dvd_sub (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega)))
  have hw : z ∣ w := hz.pow_right.dvd_of_dvd_mul_left (ann.symm ▸ dvd_zero z)
  have hzz : IsUnit z := (hz.pow_right (n:=k+1)).isUnit_of_dvd (by
    simpa [z] using dvd_sub (dvd_refl z) hw)
  obtain ⟨u,e⟩ := isUnit_iff_exists_inv.mp hzz
  refine ⟨u, isUnit_iff_exists_inv.mpr ⟨z, by rwa [mul_comm]⟩, ?_⟩
  rw [show x - x^(k+1+1) * u = (x*w) * u by
    dsimp [z] at e; linear_combination -x*e]
  exact (Commute.all ..).isNilpotent_mul_right
    ⟨i+1, by rw [mul_pow, pow_succ' w, ← mul_assoc, ann, zero_mul]⟩

private theorem unit_pow_pair (x y : R) (h : IsCoprime x y) (k : ℕ) :
    ∃ u v, IsUnit u ∧ IsUnit v ∧ x^(k+1) * u + y^(k+1) * v = x + y := by
  obtain ⟨u, hu, u0⟩ := unit_pow_mod_nil x k
  obtain ⟨v, hv, v0⟩ := unit_pow_mod_nil y k
  obtain ⟨a,b,e⟩ : IsCoprime (x^(k+1)) (y^(k+1)) := h.pow_left.pow_right
  let z := (x - x^(k+1) * u) + (y - y^(k+1) * v)
  have hz : IsNilpotent z := (Commute.all ..).isNilpotent_add u0 v0
  have lift (a u : R) (hu : IsUnit u) : IsUnit (z*a + u) :=
    ((Commute.all ..).isNilpotent_mul_right hz).isUnit_add_right_of_commute hu (Commute.all ..)
  refine ⟨_,_,lift a u hu, lift b v hv, ?_⟩
  have ez : z = _ := show z = _ + _ from rfl
  linear_combination z * e + ez

end

theorem power_admissible (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : x+y ≠ 0) (h : IsCoprime x y) (k : ℕ) :
    Admissible ![x^(k+1), x+y, y^(k+1)] where
  ne i := by fin_cases i <;> simp [hx,hy,hs]
  cop := by
    have h02 : IsCoprime (x^(k+1)) (y^(k+1)) := h.pow_left.pow_right
    have h01 : IsCoprime (x^(k+1)) (x+y) :=
      IsCoprime.pow_left (by simpa using h.mul_add_left_right 1)
    have h12 : IsCoprime (x+y) (y^(k+1)) :=
      IsCoprime.pow_right (by simpa using h.add_mul_left_left 1)
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h01,h01.symm,h02,h02.symm,h12,h12.symm]
  sol φ := by
    obtain ⟨u,v,hu,hv,e⟩ := unit_pow_pair _ _ (h.map φ) k
    refine ⟨![u,-1,v], fun i => ?_, ?_⟩
    · fin_cases i <;> simp [hu,hv]
    · rw [Fin.sum_univ_three]
      simp
      linear_combination e

/-! ### Labels of field elements -/

variable {V : Type} [AddCommGroup V]
variable (x : Additive Fˣ →+ V)

open Classical in
def mark (a : F) : V :=
  if h : a ≠ 0 then x (.ofMul (Units.mk0 a h)) else 0

theorem mark_unit (u : Fˣ) : mark x u = x (.ofMul u) := by simp [mark]

theorem mark_one : mark x 1 = 0 := by simpa using mark_unit x 1

theorem mark_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    mark x (a*b) = mark x a + mark x b := by
  simp [mark,ha,hb]

theorem mark_pow {a : F} (ha : a ≠ 0) (k : ℕ) :
    mark x (a^k) = k • mark x a := by
  induction k with
  | zero => simp [mark_one]
  | succ k ih => rw [pow_succ, mark_mul x (pow_ne_zero _ ha) ha, ih, succ_nsmul]

variable [Module ℂ V]

theorem mark_neg (a : F) : mark x (-a) = mark x a := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp
  apply smul_right_injective V (by norm_num : (2 : ℂ) ≠ 0)
  simpa only [two_smul] using (mark_pow x (neg_ne_zero.mpr ha) 2).symm.trans
    (show _ = 2 • mark x a by rw [neg_sq, mark_pow x ha])

/-! ### Coprime generators -/

variable [NumberField F]
open scoped nonZeroDivisors

private theorem principalize (I : Ideal (𝓞 F)) (hI : Prime I) :
    ∃ a : 𝓞 F, Ideal.span {a} = I ^ classNumber F := by
  let J : (Ideal (𝓞 F))⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hI.ne_zero⟩
  have h : ClassGroup.mk0 (J ^ classNumber F) = 1 := by
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨⟨a,ha⟩⟩ := (ClassGroup.mk0_eq_one_iff (J ^ classNumber F).property).mp h
  exact ⟨a,ha.symm⟩

theorem coprime_generators (hx : Submodule.span ℂ (Set.range x) = ⊤) :
    ∃ s : Set (𝓞 F), (∀ a ∈ s, a ≠ 0) ∧ s.Pairwise IsCoprime ∧
      Submodule.span ℂ ((fun a : 𝓞 F => mark x a) '' s) = ⊤ := by
  choose π hπ using principalize (F:=F)
  let s : Set (𝓞 F) := {a | IsUnit a ∨ ∃ I, ∃ hI, a = π I hI}
  have hs : ∀ a ∈ s, (a : 𝓞 F) ≠ 0 := by
    rintro a (ha|⟨I,hI,rfl⟩)
    · exact ha.ne_zero
    intro h
    apply pow_ne_zero (classNumber F) hI.ne_zero
    rw [← hπ I hI,h]; simp
  refine ⟨s, hs, ?_, ?_⟩
  · intro a ha b hb h
    rcases ha with ha|⟨I,hI,rfl⟩
    · exact isCoprime_one_left.of_isCoprime_of_dvd_left ha.dvd
    rcases hb with hb|⟨J,hJ,rfl⟩
    · exact isCoprime_one_right.of_isCoprime_of_dvd_right hb.dvd
    rw [← Ideal.isCoprime_span_singleton_iff,hπ,hπ]
    have max (K : Ideal (𝓞 F)) (hK : Prime K) :=
      ((Ideal.prime_iff_isPrime hK.ne_zero).mp hK).isMaximal hK.ne_zero
    exact (Ideal.isCoprime_iff_sup_eq.mpr ((max I hI).coprime_of_ne (max J hJ)
      (by rintro rfl; exact h rfl))).pow_left.pow_right
  let S := Submodule.span ℂ ((fun a : 𝓞 F => mark x a) '' s)
  have incl (a : 𝓞 F) (ha : a ∈ s) : mark x a ∈ S :=
    Submodule.subset_span ⟨a,ha,rfl⟩
  have build (I : Ideal (𝓞 F)) (hI : I ≠ 0) :
      ∃ a : 𝓞 F, a ≠ 0 ∧ mark x a ∈ S ∧ Ideal.span {a} = I ^ classNumber F := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (hI rfl).elim
    | h₂ J hJ =>
      have : J = 1 := by simpa using Ideal.isUnit_iff.mp hJ
      refine ⟨1,one_ne_zero,incl _ (.inl isUnit_one),?_⟩
      rw [this, one_pow]; simp
    | h₃ J P hJ hP ih =>
      obtain ⟨a,ha,ma,e⟩ := ih hJ
      have h : π P hP ∈ s := .inr ⟨P,hP,rfl⟩
      refine ⟨π P hP * a,mul_ne_zero (hs _ h) ha, ?_, ?_⟩
      · push_cast
        rw [mark_mul x (by simpa using hs _ h) (by simpa using ha)]
        exact S.add_mem (incl _ h) ma
      · rw [mul_pow, ← Ideal.span_singleton_mul_span_singleton, hπ, e]
  have all_int (a : 𝓞 F) (ha : (a : F) ≠ 0) : mark x a ∈ S := by
    obtain ⟨b,hb,mb,e⟩ := build (Ideal.span {a}) (by simpa [Ideal.zero_eq_bot] using ha)
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton] at e
    obtain ⟨u,hu⟩ := e
    have nz : (classNumber F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (classNumber_ne_zero F)
    apply (S.smul_mem_iff nz).mp
    rw [Nat.cast_smul_eq_nsmul, ← mark_pow x ha, show (a : F)^_ = ↑(a^classNumber F) by simp, ← hu]
    push_cast
    rw [mark_mul x (by simpa using hb) (by simp)]
    exact S.add_mem mb (incl _ (.inl u.isUnit))
  rw [eq_top_iff, ← hx, Submodule.span_le]
  rintro _ ⟨u,rfl⟩
  let z := u.toMul.val
  have hz : z ≠ 0 := Units.ne_zero _
  obtain ⟨a,b,-,e⟩ := IsFractionRing.div_surjective (𝓞 F) z
  change (a : F) / b = z at e
  have nb : (b : F) ≠ 0 := by intro h; rw [h, div_zero] at e; exact hz e.symm
  replace e := (div_eq_iff nb).mp e
  have m := all_int a (e ▸ mul_ne_zero hz nb)
  rw [e, mark_mul x hz nb, S.add_mem_iff_left (all_int b nb)] at m
  exact (mark_unit x _ ▸ m : x u ∈ S)

/-! ### Freeing both variables -/

/-- Label of a column. -/
def pair (a : Row → 𝓞 F) : V × V :=
  (mark x (a 0) - mark x (a 2), mark x (a 1) - mark x (a 2))

def TranslateZeros (p : V × V → ℂ) : Prop :=
  ∀ s : Finset (Row → 𝓞 F), (∀ c ∈ s, Admissible c) →
    ∃ w, ∀ c ∈ s, p (pair x c + w) = 0

open Finset DegreeLE
variable {d : ℕ} {p : V × V → ℂ}

private theorem direction_zero (hp : DegreeLE d p) (h : TranslateZeros x p)
    {a c : 𝓞 F} (ha : a ≠ 0) (hc : c ≠ 0) (hac : IsCoprime a c) :
    top d p (mark x a - mark x c, - mark x c) = 0 := by
  classical
  wlog hs : a+c ≠ 0 generalizing a
  · have h' : -a+c ≠ 0 := by
      rw [show c = -a from eq_neg_of_add_eq_zero_right (not_not.mp hs)]
      rw [← two_mul]
      exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr ha)
    simpa [mark_neg] using this (neg_ne_zero.mpr ha) hac.neg_left h'
  let u (k : ℕ) := ![a^(k+1), a+c, c^(k+1)]
  obtain ⟨w, hw⟩ := h ((range (d+1)).image u)
    (by intro _ hx; obtain ⟨k,-,rfl⟩ := mem_image.mp hx; exact power_admissible _ _ ha hc hs hac k)
  refine hp.top_zero_of_line_zero (a := w + (0,mark x ((a+c : 𝓞 F)))) ?_
  refine hp.line_zero _ _ (range (d+1)) (fun k => ↑(k+1))
    (by intro i _ j _; simp) (by simp) ?_
  intro k hk
  rw [add_assoc, add_comm w, Nat.cast_smul_eq_nsmul, ← hw (u k) (mem_image_of_mem _ hk)]
  congr 2
  have ha' : (a : F) ≠ 0 := by simpa
  have hc' : (c : F) ≠ 0 := by simpa
  ext <;> simp [u,pair,mark_pow x ha', mark_pow x hc',sub_eq_add_neg,smul_add]

private theorem sweep {s : Set (𝓞 F)}
    (hs : ∀ a ∈ s, a ≠ 0)
    (hgen : Submodule.span ℂ ((fun a : 𝓞 F => mark x a) '' s) = ⊤)
    (c : 𝓞 F) (hcop : ∀ b ∈ s, b ≠ c → IsCoprime b c)
    {q : V → ℂ} (hq : DegreeLE d q)
    (hz : ∀ a : 𝓞 F, a ≠ 0 → IsCoprime a c →
      ∀ n : ℕ, 0 < n → q (mark x a - n • mark x c) = 0)
    (v : V) :
    q v = 0 := by
  let r := {y | ∃ (a : 𝓞 F), a ≠ 0 ∧ IsCoprime a c ∧ ∃ n : ℕ, 0 < n ∧ y = mark x a - n • mark x c}
  have r0 : - mark x c ∈ r :=
    ⟨1,one_ne_zero,isCoprime_one_left,1,Nat.zero_lt_one,by simp [mark_one]⟩
  have hr : Submodule.span ℂ r = ⊤ := by
    rw [eq_top_iff, ← hgen, Submodule.span_le]
    rintro _ ⟨b,hb,rfl⟩
    have h0 : mark x c ∈ Submodule.span ℂ r :=
      neg_mem_iff.mp (Submodule.subset_span r0)
    rcases eq_or_ne b c with rfl|hne
    · exact h0
    simpa using (Submodule.span ℂ r).add_mem
      (Submodule.subset_span (show mark x b - mark x c ∈ r from
        ⟨b,hs b hb,hcop b hb hne,1,Nat.zero_lt_one,by simp⟩)) h0
  rw [show v = - mark x c + (mark x c + v) by simp]
  refine hq.extend_zero (r:=r) (s:=r) ?_ ?_ _ r0 _ (by simp [hr])
  · rintro _ ⟨_,ha,h,_,hn,rfl⟩
    exact hz _ ha h _ hn
  · rintro _ ⟨a,ha,h,m,hm,rfl⟩ _ ⟨b,hb,h',n,hn,rfl⟩
    refine ⟨a*b,mul_ne_zero ha hb,h.mul_left h',m+n,by omega,?_⟩
    push_cast
    rw [mark_mul x (by simpa) (by simpa), add_smul]; abel

private theorem top_zero (hx : Submodule.span ℂ (Set.range x) = ⊤)
    (hp : DegreeLE d p) (haff : ∀ v, DegreeLE 1 (fun y => p (v,y)))
    (h : TranslateZeros x p) (arg : V × V) :
    top d p arg = 0 := by
  obtain ⟨s,hs,hpair,hgen⟩ := coprime_generators x hx
  let q (v y : V) := top d p (v,y)
  have hq y : DegreeLE d (fun v => q v y) := hp.degree_top.pre (.prodMk .id (.const y))
  -- First sweep, with second argument zero
  have q0 : ∀ v, q v 0 = 0 := by
    refine sweep x hs hgen 1 (fun _ _ _ => isCoprime_one_right) (hq 0) ?_
    intro a ha hac n _
    simpa [q,mark_one] using direction_zero x hp h ha one_ne_zero hac
  have qa (v) : DegreeLE 1 (q v) := by
    simp only [q, top, lineCoeff, zero_add, Prod.smul_mk]
    exact .sum (fun _ _ => .const_smul ((haff _).pre (.const_smul .id _)) _)
  have qsm (v y) (t : ℂ) : q v (t • y) = t • q v y := by
    simpa [q0] using (qa v).one_line 0 y t
  obtain ⟨v,y⟩ := arg
  change q v y = 0
  have hym : y ∈ Submodule.span ℂ ((fun a : 𝓞 F => mark x a) '' s) := by simp [hgen]
  induction hym using Submodule.span_induction with
  | zero => exact q0 v
  | add y z _ _ hy hz => simpa [q0,hy,hz] using (qa v).one_line y z 1
  | smul _ _ _ hy => rw [qsm,hy,smul_zero]
  | mem y hym =>
    -- Sweep with second argument mark(c), using linearity for c^n.
    obtain ⟨c,hc,rfl⟩ := hym
    refine sweep x hs hgen c (fun _ hb => hpair hb hc) (hq _) ?_ v
    intro a ha hac n hn
    have ne : -(n : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')
    apply smul_right_injective ℂ ne
    dsimp only
    rw [smul_zero, ← qsm, neg_smul, Nat.cast_smul_eq_nsmul]
    have hc' : (c : F) ≠ 0 := by simpa using hs c hc
    simpa [mark_pow x hc'] using direction_zero x hp h ha
      (pow_ne_zero n (hs c hc)) hac.pow_right

theorem zero_of_translates (hx : Submodule.span ℂ (Set.range x) = ⊤)
    (hp : DegreeLE d p) (haff : ∀ v, DegreeLE 1 (fun y => p (v,y)))
    (h : TranslateZeros x p) : ∀ arg, p arg = 0 := by
  induction d with
  | zero => exact hp.eq_of_top_zero (top_zero x hx hp haff h)
  | succ _ ih => exact ih (hp.lower (top_zero x hx hp haff h))

/-! ### Incidence of columns -/

def NonzeroRows (a : Row → 𝓞 F) := ∀ i, a i ≠ 0

omit [NumberField F] in
theorem NonzeroRows.mul {a b : Row → 𝓞 F} (ha : NonzeroRows a) (hb : NonzeroRows b) :
    NonzeroRows (a*b) := fun i => mul_ne_zero (ha i) (hb i)

omit [NumberField F] in
theorem NonzeroRows.prod {ι : Type*} {s : Finset ι} {a : ι → Row → 𝓞 F}
    (ha : ∀ j ∈ s, NonzeroRows (a j)) : NonzeroRows (∏ j ∈ s, a j) := by
  intro i
  rw [prod_apply]
  exact prod_ne_zero_iff.mpr (fun _ hj => ha _ hj i)

omit [NumberField F] in
theorem NonzeroRows.coe {a : Row → 𝓞 F} (ha : NonzeroRows a) (i : Row) :
    (a i : F) ≠ 0 := by simpa using ha i

omit [NumberField F] [Module ℂ V] in
theorem pair_mul {a b : Row → 𝓞 F} (ha : NonzeroRows a) (hb : NonzeroRows b) :
    pair x (a*b) = pair x a + pair x b := by
  have h (i : Row) : mark x ((a*b) i) = mark x (a i) + mark x (b i) :=
    mark_mul x (ha.coe i) (hb.coe i)
  simp_rw [pair, h, Prod.mk_add_mk]
  congr 1 <;> abel

omit [NumberField F] [Module ℂ V] in
theorem pair_prod {ι : Type*} {s : Finset ι} {a : ι → Row → 𝓞 F}
    (ha : ∀ j ∈ s, NonzeroRows (a j)) :
    pair x (∏ j ∈ s, a j) = ∑ j ∈ s, pair x (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair]
  | @insert j s hj ih =>
    have h : ∀ i ∈ s, NonzeroRows (a i) := fun _ hi => ha _ (mem_insert_of_mem hi)
    rw [prod_insert hj, sum_insert hj,
      pair_mul x (ha _ (mem_insert_self ..)) (.prod h), ih h]

/-- Argument attached to a triple. -/
def argument (a : Row → 𝓞 F) : F := (a 0 : F) / (-a 2 : F)

omit [NumberField F] in
theorem steinberg {a : Row → 𝓞 F} (ha : NonzeroRows a) (hs : ∑ i, a i = 0) :
    ∃ u v : Fˣ, (u : F) + v = 1 ∧ (u : F) = argument a ∧
      pair x a = (x (.ofMul u), x (.ofMul v)) := by
  have h2 := neg_ne_zero.mpr (ha.coe 2)
  let u (i : Row) := Units.mk0 _ (div_ne_zero (ha.coe i) h2)
  have val (i : Row) : (u i : F) = (a i : F) / (-a 2 : F) := rfl
  refine ⟨u 0,u 1,?_,rfl,?_⟩
  · rw [val, val, ← add_div, div_eq_iff h2, one_mul, ← add_eq_zero_iff_eq_neg]
    rw [Fin.sum_univ_three] at hs
    simpa using congrArg (fun z : 𝓞 F => (z : F)) hs
  · have e (i : Row) : mark x (a i) - mark x (a 2) = x (.ofMul (u i)) := by
      have hv : (u i : F) * (-a 2 : F) = (a i : F) := (eq_div_iff h2).mp (val i)
      rw [sub_eq_iff_eq_add, ← hv, mark_mul x (u i).ne_zero h2, mark_unit, mark_neg]
    exact Prod.ext (e 0) (e 1)


end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
