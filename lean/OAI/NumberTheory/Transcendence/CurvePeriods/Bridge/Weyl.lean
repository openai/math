module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Bounds

/-!
# Weyl decomposition on joint clocks

Characterization (over infinite domains) of filtered matrices by ordinary Weyl terms on the
finite masks. A term is a Hasse derivative of multi-order `a`, followed
by multiplication by the monomial of multi-degree `b`.

In this decomposition the coefficient of a term is simply read off
in the symbol's constant row. The flags limit the derivative orders,
and the degree rise condition limits `b-a`; the derivative can be
taken within the input mask. Thus no quotient or boundary corrections
are needed in the calculus.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Clock

open PolyAction MvPolynomial
open scoped Matrix

variable {I C Y : Type} {R S : Type*} {A B : Clock I C Y} {q : I → ℕ}

open Classical in
/-- Matrix entries: an input monomial `e` contributes only for
`a ≤ e` and then to `e - a + b`.

For well-formed rise this destination always exists. -/
def weyl (R : Type*) [CommSemiring R] (a : A.Idx) (b : B.Idx) :
    Matrix B.Idx A.Idx R :=
  Matrix.of fun d e ↦ if e.val + b.val = d.val + a.val then e.val.choose a.val else 0

/-- The allowed terms. -/
structure WeylOK (q : I → ℕ) (a : A.Idx) (b : B.Idx) : Prop where
  rise : RiseRel b a
  bound i c : flag i c a.val ≤ q i

section
variable [CommSemiring R]

theorem weyl_apply (a : A.Idx) (b : B.Idx) (d : B.Idx) (e : A.Idx)
    [Decidable (e.val + b.val = d.val + a.val)] :
    weyl R a b d e =
      if e.val + b.val = d.val + a.val then (e.val.choose a.val : R) else 0 := by
  simp [weyl]

theorem weyl_map [CommSemiring S] (a : A.Idx) (b : B.Idx) (f : R →+* S) :
    (weyl R a b).map f = weyl S a b := by
  classical
  exact Matrix.ext fun d e ↦ by simp [weyl_apply, apply_ite f]

variable {a : A.Idx} {b : B.Idx}

theorem of_weyl_ne {d : B.Idx} {e : A.Idx} (hne : weyl R a b d e ≠ 0) :
    ∃ m, e.val = a.val + m ∧ d.val = b.val + m := by
  classical
  rw [weyl_apply] at hne
  split at hne
  · rename_i he
    have hle : a.val ≤ e.val := by
      by_contra h
      rw [Finsupp.choose_eq_zero_iff.mpr h, Nat.cast_zero] at hne
      contradiction
    obtain ⟨m, hm⟩ := exists_add_of_le hle
    refine ⟨m, hm, add_right_cancel (b := a.val) ?_⟩
    rw [← he, hm]
    ac_rfl
  · contradiction

theorem weyl_rise (hr : RiseRel b a) : Routed RiseRel (weyl R a b) := by
  intro d e hne
  obtain ⟨m, he, hd⟩ := of_weyl_ne hne
  rw [RiseRel, hd, he, RiseOK.add_iff]
  exact hr

theorem weyl_drop (h : WeylOK q a b) : Routed (DropRel q) (weyl R a b) := by
  intro d e hne
  obtain ⟨m, he, hd⟩ := of_weyl_ne hne
  intro i c
  rw [hd, he, map_add, map_add]
  have := h.bound i c
  omega

end

/-! ## Polynomial output probes -/

variable [Fintype I] [Fintype C] [Fintype Y]

section
variable [CommSemiring R]

/-- Evaluate the polynomial output at a point. -/
def probe (u : Alphabet I C Y → R) (F : Matrix B.Idx A.Idx R) (e : A.Idx) : R :=
  (B.shift u * F) 0 e

theorem probe_poly (F : Matrix B.Idx A.Idx R) (e : A.Idx) :
    probe X (F.map MvPolynomial.C) e = ∑ d, monomial d.val (F d e) := by
  rw [probe, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [shift_zero_row, monoEval_X, Matrix.map_apply, mul_comm, C_mul_monomial, mul_one]

theorem coeff_probe (F : Matrix B.Idx A.Idx R) (d : B.Idx) (e : A.Idx) :
    coeff d.val (probe X (F.map MvPolynomial.C) e) = F d e := by
  classical
  rw [probe_poly]
  simp [coeff_sum, coeff_monomial, Idx.val_injective.eq_iff]

theorem probe_sum {ι : Type*} (u : Alphabet I C Y → R)
    (s : Finset ι) (F : ι → Matrix B.Idx A.Idx R) (e : A.Idx) :
    probe u (∑ i ∈ s, F i) e = ∑ i ∈ s, probe u (F i) e := by
  simp only [probe, Matrix.mul_sum, Matrix.sum_apply]

theorem probe_smul (u : Alphabet I C Y → R)
    (c : R) (F : Matrix B.Idx A.Idx R) (e : A.Idx) :
    probe u (c • F) e = c * probe u F e := by
  rw [probe, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, probe]

theorem probe_weyl (u : Alphabet I C Y → R) {a : A.Idx} {b : B.Idx}
    (hr : RiseRel b a) (e : A.Idx) :
    probe u (weyl R a b) e = monoEval b.val u * A.shift u a e := by
  classical
  rw [probe, Matrix.mul_apply]
  by_cases hle : a.val ≤ e.val
  · have r : RiseOK B A (b.val + (e.val - a.val)) e.val := by
      simpa only [add_tsub_cancel_of_le hle] using
        (RiseOK.add_iff (f := e.val - a.val)).mpr hr
    let d : B.Idx := ⟨_, r.allows e.mem⟩
    have he : e.val + b.val = d.val + a.val := by
      change _ = b.val + (e.val - a.val) + a.val
      rw [add_assoc, tsub_add_cancel_of_le hle, add_comm]
    rw [Finset.sum_eq_single d]
    · rw [shift_zero_row, weyl_apply, ite_eq_left he, shift_apply,
        show d.val = b.val + (e.val - a.val) from rfl, monoEval_add]
      ac_rfl
    · intro d' _ hne
      have hn : e.val + b.val ≠ d'.val + a.val :=
        fun he' ↦ hne (Idx.val_injective (add_right_cancel (he'.symm.trans he)))
      rw [weyl_apply, ite_eq_right hn, mul_zero]
    · simp
  · rw [shift_eq_zero _ _ hle, mul_zero]
    apply Finset.sum_eq_zero
    intro d _
    rw [weyl_apply, Finsupp.choose_eq_zero_iff.mpr hle, Nat.cast_zero, ite_self, mul_zero]

end

section
variable [CommRing R] {a : A.Idx} {b : B.Idx}

theorem probe_center_weyl (u v : Alphabet I C Y → R)
    (hr : RiseRel b a) (e : A.Idx) :
    probe u (center v (weyl R a b)) e = monoEval b.val (u + v) * A.shift u a e := by
  rw [probe, center, ← Matrix.mul_assoc, ← Matrix.mul_assoc, shift_mul, Matrix.mul_apply]
  calc
    _ = ∑ c, (monoEval b.val (u + v) * A.shift (u + v) a c) * A.shift (-v) c e :=
      Finset.sum_congr rfl fun c _ ↦ congrArg (· * _) (probe_weyl _ hr c)
    _ = _ := by
      simp only [mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, shift_mul, add_neg_cancel_right]

theorem filtered_weyl (h : WeylOK q a b) : Filtered q (weyl R a b) where
  rise := weyl_rise h.rise
  drop v := by
    intro d e hne
    change center v _ d e ≠ 0 at hne
    rw [← coeff_probe (center _ _) d e, center_map, weyl_map, probe_center_weyl _ _ h.rise] at hne
    by_cases hle : a.val ≤ e.val
    · rw [shift_apply, monoEval_X, ← mul_assoc, ← mem_support_iff] at hne
      obtain ⟨c, -, f, hf, hd⟩ := mem_support_mul hne
      rw [eq_of_mem_support_monomial hf] at hd
      have he := tsub_add_cancel_of_le hle
      generalize e.val - a.val = m at hd he
      intro i z
      rw [← hd, ← he, map_add, map_add]
      have := h.bound i z
      omega
    · rw [shift_eq_zero _ _ hle, mul_zero, coeff_zero_apply] at hne
      contradiction

/-! ## Analysis -/

variable {F : Matrix B.Idx A.Idx R}

theorem probe_symbol (F : Matrix B.Idx A.Idx R) (e : A.Idx) :
    probe X (F.map MvPolynomial.C) e = ∑ a, symbol F 0 a * A.shift X a e := by
  rw [← Matrix.mul_apply, symbol, center_mul_shift, probe]

theorem symbol_zero_row (F : Matrix B.Idx A.Idx R) (a : A.Idx) :
    symbol F 0 a =
    ∑ c : A.Idx, ∑ d : B.Idx, monomial d.val (F d c) * A.shift (-X) c a := by
  rw [symbol, center, Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun c _ ↦ by rw [← Finset.sum_mul, ← probe_poly, probe])

theorem shift_neg_X (A : Clock I C Y) (c a : A.Idx) :
    A.shift (-X) c a =
      monomial (a.val - c.val) (A.shift (fun _ ↦ (-1 : R)) c a) := by
  let v : Alphabet I C Y → R := fun _ ↦ -1
  have he : -X = (MvPolynomial.C ∘ v) * X := funext fun x ↦ by simp [v]
  rw [he, shift_apply, monoEval_mul, monoEval_X, Function.comp_def,
    ← map_monoEval, C_mul_monomial, mul_one,
    ← map_natCast MvPolynomial.C, C_mul_monomial, shift_apply]

theorem symbol_support_rise (h : Routed RiseRel F) {a : A.Idx} {e : Mon I C Y}
    (he : e ∈ (symbol F 0 a).support) : RiseOK B A e a.val := by
  rw [symbol_zero_row] at he
  obtain ⟨c, -, he⟩ := mem_support_sum he
  obtain ⟨d, -, he⟩ := mem_support_sum he
  have hF : F d c ≠ 0 := by
    intro hn
    rw [hn, map_zero, zero_mul] at he
    simp at he
  have hle : c.val ≤ a.val := by
    by_contra hn
    rw [shift_eq_zero _ _ hn, mul_zero] at he
    simp at he
  rw [shift_neg_X, monomial_mul_monomial] at he
  rw [eq_of_mem_support_monomial he]
  simpa only [add_tsub_cancel_of_le hle] using
    (RiseOK.add_iff (f := a.val - c.val)).mpr (h hF)

def weylCoeff (F : Matrix B.Idx A.Idx R) (a : A.Idx) (b : B.Idx) : R :=
  coeff b.val (symbol F 0 a)

theorem symbol_weylCoeff (h : Routed RiseRel F) (a : A.Idx) :
    symbol F 0 a = ∑ b : B.Idx, monomial b.val (weylCoeff F a b) :=
  (sum_monomial_coeff_on Idx.val Idx.val_injective _
    (fun _ he ↦ ⟨⟨_, (symbol_support_rise h he).allows a.mem⟩, rfl⟩)).symm

theorem rise_of_weylCoeff (h : Routed RiseRel F) (hne : weylCoeff F a b ≠ 0) :
    RiseRel b a :=
  symbol_support_rise h (mem_support_iff.mpr hne)

theorem Filtered.ok [Infinite R] [IsDomain R] (h : Filtered q F) (hne : weylCoeff F a b ≠ 0) :
    WeylOK q a b where
  rise := rise_of_weylCoeff h.rise hne
  bound i c := by
    have hs : symbol F 0 a ≠ 0 := by
      intro hz
      exact hne (by rw [weylCoeff, hz, coeff_zero_apply])
    simpa using h.drop_symbol hs i c

theorem mapMat_smul {m n : Type*} [CommRing S] (f : R →+* S) (r : R) (M : Matrix m n R) :
    (r • M).map f = f r • M.map f :=
  Matrix.ext fun i j ↦ map_mul f r (M i j)

private theorem probe_term (h : Routed RiseRel F) (a : A.Idx) (b : B.Idx) (e : A.Idx) :
    probe X ((weylCoeff F a b • weyl R a b).map MvPolynomial.C) e =
      monomial b.val (weylCoeff F a b) * A.shift X a e := by
  by_cases hz : weylCoeff F a b = 0
  · rw [hz, zero_smul, Matrix.map_zero _ (map_zero _), probe, Matrix.mul_zero,
      Matrix.zero_apply, map_zero, zero_mul]
  rw [mapMat_smul, probe_smul, weyl_map, probe_weyl _ (rise_of_weylCoeff h hz),
    monoEval_X, ← mul_assoc, C_mul_monomial, mul_one]

/-- Weyl reconstruction. Supporting the coefficients in-mask just
requires degree-rise limits. Drop further limits derivative orders
(`Filtered.ok`). -/
theorem sum_weyl (h : Routed RiseRel F) :
    ∑ a, ∑ b, weylCoeff F a b • weyl R a b = F := by
  apply Matrix.ext
  intro d e
  refine (coeff_probe _ d e).symm.trans (Eq.trans ?_ (coeff_probe F d e))
  simp only [Bridge.mapMat_sum, probe_sum, probe_term h]
  rw [probe_symbol]
  simp only [symbol_weylCoeff h, Finset.sum_mul]

/-! ## A retraction onto the filtered matrices -/

open Classical in
def project (q : I → ℕ) (F : Matrix B.Idx A.Idx R) : Matrix B.Idx A.Idx R :=
  ∑ a, ∑ b, if WeylOK q a b then weylCoeff F a b • weyl R a b else 0

theorem filtered_project (q : I → ℕ) (F : Matrix B.Idx A.Idx R) : Filtered q (project q F) := by
  unfold project
  refine .sum fun a _ ↦ .sum fun b _ ↦ ?_
  split
  · rename_i h
    exact (filtered_weyl h).smul _
  · exact .zero

theorem Filtered.project_eq [Infinite R] [IsDomain R] (h : Filtered q F) :
    project q F = F := by
  refine Eq.trans ?_ (sum_weyl h.rise)
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split
  · rfl
  · rename_i hn
    rw [not_ne_iff.mp (mt h.ok hn), zero_smul]

theorem symbol_map [CommRing S] (F : Matrix B.Idx A.Idx R) (f : R →+* S) :
    symbol (F.map f) = (symbol F).map (map f) := by
  rw [symbol, symbol, center_map, show map f ∘ X = (X : Alphabet I C Y → _) from
    funext fun _ ↦ map_X _ _]
  exact congrArg (center X) (Matrix.ext fun i j ↦ (map_C f (F i j)).symm)

theorem weylCoeff_map [CommRing S] (F : Matrix B.Idx A.Idx R)
    (f : R →+* S) (a : A.Idx) (b : B.Idx) :
    weylCoeff (F.map f) a b = f (weylCoeff F a b) := by
  rw [weylCoeff, symbol_map, Matrix.map_apply, coeff_map_apply, weylCoeff]

theorem project_map [CommRing S] (q : I → ℕ) (F : Matrix B.Idx A.Idx R) (f : R →+* S) :
    project q (F.map f) = (project q F).map f := by
  simp only [project, weylCoeff_map, Bridge.mapMat_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split
  · rw [mapMat_smul, weyl_map]
  · rw [Matrix.map_zero _ (map_zero _)]

theorem symbol_sub (F G : Matrix B.Idx A.Idx R) :
    symbol (F - G) = symbol F - symbol G := by
  simp only [symbol, center, Matrix.map_sub _ (map_sub _), Matrix.mul_sub, Matrix.sub_mul]

theorem weylCoeff_sub (F G : Matrix B.Idx A.Idx R) (a : A.Idx) (b : B.Idx) :
    weylCoeff (F - G) a b = weylCoeff F a b - weylCoeff G a b := by
  simp only [weylCoeff, symbol_sub, Matrix.sub_apply, coeff_sub]

theorem project_sub (q : I → ℕ) (F G : Matrix B.Idx A.Idx R) :
    project q (F - G) = project q F - project q G := by
  simp only [project, weylCoeff_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split
  · rw [sub_smul]
  · rw [sub_zero]

end

/-! ## Norms -/

open scoped Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

/-- An upper bound on the cost of bounded translations and Weyl terms. -/
def overhead (A : Clock I C Y) : ℝ := Fintype.card A.Idx * 2 ^ A.order

theorem overhead_nonneg (A : Clock I C Y) : 0 ≤ A.overhead := by
  unfold overhead
  positivity

variable [SeminormedCommRing R] [NormOneClass R]

theorem norm_shift_le_overhead (A : Clock I C Y)
    {u : Alphabet I C Y → R} (hu : ∀ x, ‖u x‖ ≤ 1) :
    ‖A.shift u‖ ≤ A.overhead := by
  rw [overhead, ← one_add_one_eq_two]
  exact norm_shift_le _ zero_le_one hu

theorem norm_weyl (a : A.Idx) (b : B.Idx) : ‖weyl R a b‖ ≤ A.overhead := by
  classical
  refine Matrix.opNorm_le_card (by positivity) fun d e ↦ ?_
  rw [weyl_apply]
  split
  · rw [← nsmul_one]
    refine norm_nsmul_le.trans ?_
    rw [norm_one, mul_one]
    exact_mod_cast (Finsupp.choose_le_two_pow ..).trans
      (Nat.pow_le_pow_right (by decide) e.degree_le)
  · rw [norm_zero]; positivity

theorem norm_symbol (F : Matrix B.Idx A.Idx R) :
    ‖symbol F‖ ≤ B.overhead * ‖F‖ * A.overhead := by
  have h : ‖F.map (MvPolynomial.C (σ := Alphabet I C Y))‖ ≤ ‖F‖ :=
    Matrix.opNorm_map_le _ _ fun _ ↦ by simp
  exact (Matrix.linfty_opNorm_mul ..).trans
    (mul_le_mul
      ((Matrix.linfty_opNorm_mul ..).trans
        (mul_le_mul (norm_shift_le_overhead _ (by simp)) h
          (norm_nonneg _) (overhead_nonneg _)))
      (norm_shift_le_overhead _ (by simp)) (norm_nonneg _)
      (mul_nonneg (overhead_nonneg _) (norm_nonneg _)))

theorem norm_weylCoeff (F : Matrix B.Idx A.Idx R) (a : A.Idx) (b : B.Idx) :
    ‖weylCoeff F a b‖ ≤ B.overhead * ‖F‖ * A.overhead :=
  (norm_coeff_le ..).trans (((symbol F).entry_le_opNorm ..).trans (norm_symbol F))

def projectCost (A B : Clock I C Y) : ℝ :=
  Fintype.card A.Idx * (Fintype.card B.Idx * (B.overhead * A.overhead * A.overhead))

theorem projectCost_nonneg (A B : Clock I C Y) : 0 ≤ projectCost A B := by
  unfold projectCost overhead
  positivity

theorem norm_project (q : I → ℕ) (F : Matrix B.Idx A.Idx R) :
    ‖project q F‖ ≤ projectCost A B * ‖F‖ := by
  rw [projectCost, mul_assoc, mul_assoc (Fintype.card B.Idx : ℝ),
    show B.overhead * A.overhead * A.overhead * ‖F‖ =
      B.overhead * ‖F‖ * A.overhead * A.overhead by ac_rfl]
  refine (norm_sum_le ..).trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro a _
  refine (norm_sum_le ..).trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro b _
  split
  · exact (norm_smul_le ..).trans (mul_le_mul (norm_weylCoeff F a b)
      (norm_weyl a b) (norm_nonneg _) (by unfold overhead; positivity))
  · rw [norm_zero]; unfold overhead; positivity

/-! ## Comparison with seed operators -/

open Seed

theorem shift_prod {P : Type} [CommSemiring P] (u : Alphabet I C Y → P)
    (d e : A.Idx) :
    A.shift u d e = ∏ x, pascal (u x) (d.val x) (e.val x) := by
  classical
  rw [shift_eq, aff_apply, coeff_monoEval_affine_shift_prod]
  rfl

/-- Weyl term after translation: exact product formula with no truncation. -/
theorem weyl_shift_apply {P : Type} [CommSemiring P] (a : A.Idx) (b : B.Idx)
    (u : Alphabet I C Y → P) (d : B.Idx) (e : A.Idx) :
    (weyl P a b * A.shift u) d e =
      ∏ x, op (u x) (a.val x) (b.val x) (d.val x) (e.val x) := by
  classical
  rw [Matrix.mul_apply]
  by_cases hle : b.val ≤ d.val
  · let m := d.val - b.val + a.val
    have hm : m + b.val = d.val + a.val := by
      rw [show m = d.val - b.val + a.val from rfl, add_right_comm, tsub_add_cancel_of_le hle]
    have hw (f : A.Idx) : weyl P a b d f =
        if f.val = m then (f.val.choose a.val : P) else 0 := by
      simp only [weyl_apply, ← hm, add_left_inj]
    have hop (x) : op (u x) (a.val x) (b.val x) (d.val x) (e.val x) =
        ((m x).choose (a.val x) : P) * pascal (u x) (m x) (e.val x) := by
      rw [op, ite_eq_left (hle x)]
      simp [m]
    simp only [hop]
    by_cases hin : A.Allows m
    · rw [Finset.sum_eq_single (⟨m, hin⟩ : A.Idx)]
      · rw [hw, ite_eq_left rfl, shift_prod, Finsupp.choose_fintype, Nat.cast_prod,
          Finset.prod_mul_distrib]
      · intro f _ hf
        rw [hw, ite_eq_right (fun he ↦ hf (Idx.val_injective he)), zero_mul]
      · simp
    · rw [Finset.sum_eq_zero]
      · obtain ⟨x, hx⟩ := not_forall.mp (mt e.mem.mono hin)
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
        rw [pascal, Nat.choose_eq_zero_of_lt (lt_of_not_ge hx), Nat.cast_zero, zero_mul, mul_zero]
      intro f _
      have hne : f.val ≠ m := fun he ↦ hin (he ▸ f.mem)
      rw [hw, ite_eq_right hne, zero_mul]
  · rw [Finset.sum_eq_zero]
    · obtain ⟨x, hx⟩ := not_forall.mp hle
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      rw [op, ite_eq_right hx]
    intro f _
    rw [show weyl P a b d f = 0 from by
      by_contra hn
      obtain ⟨m, -, he⟩ := of_weyl_ne hn
      exact hle (he ▸ le_self_add), zero_mul]

end OAI.NumberTheory.Transcendence.CurvePeriods.Clock
