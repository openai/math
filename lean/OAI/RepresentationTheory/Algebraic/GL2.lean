import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import OAI.RepresentationTheory.Algebraic.SymmetricPowers

/-!
Characters, matrix coefficients and tensor power multiplicities for the general linear group in
dimension two.
-/

/-! Independence of coefficients. -/

namespace OAI.RepresentationTheory.Algebraic.GL2

noncomputable section

open scoped Classical TensorProduct
open Module

theorem irrep_leading (s : HighestWeight) (i j : s.idx) (N : ℕ) (hN : s.degree ≤ N)
    (z : ℂˣ) (x y : ℂ) :
    laurent N (fun t => (irrep s).m
      (center z * ((lower x * torus t) * upper y)) i j) =
    if s.degree = N then (z : ℂ)^s.centralWeight * x^i.val * (s.degree.choose j.val) *
      y^j.val else 0 := by
  simp only [MatrixRep.mul, irrep_center, smul_mul_assoc, one_mul, Matrix.smul_apply,
    smul_eq_mul, irrep_torus]
  rw [map_mul_fun]
  simp_rw [Matrix.mul_apply (M := _) (N := (irrep s).m (upper y)), Matrix.mul_diagonal]
  simp only [map_sum_fun, map_mul_right_fun, map_mul_fun, laurent_zpow, smul_eq_mul]
  rw [Finset.sum_eq_single 0]
  · rw [irrep_upper, irrep_lower]
    simp only [HighestWeight.weight, Fin.val_zero, CharP.cast_eq_zero, mul_zero, sub_zero,
        Int.ofNat_inj]
    split <;> ring
  · intro a _ ha
    rw [ite_eq_right, mul_zero, mul_zero]
    have : a.val ≠ 0 := fun e => ha (Fin.ext e)
    unfold HighestWeight.weight; omega
  · simp

private def join {X V : Type} [AddCommGroup V] [Module ℂ V]
    (l : Dual ℂ (X → ℂ)) (m : X → Dual ℂ V) : Dual ℂ V :=
  l ∘ₗ LinearMap.pi m

private def test (r : Indices HighestWeight.idx) : Dual ℂ (G → ℂ) :=
  join (laurent r.1.centralWeight) fun z =>
  join (laurent r.2.1.val) fun x =>
  join (laurent r.2.2.val) fun y =>
  join (laurent r.1.degree) fun t =>
    LinearMap.proj (center z * ((lower x * torus t) * upper y))

private theorem test_coeff (r q : Indices HighestWeight.idx) (h : q.1.degree ≤ r.1.degree) :
    test r (coeffs irrep q) =
      if q = r then (q.1.degree.choose q.2.2.val : ℂ) else 0 := by
  change laurent r.1.centralWeight (fun z =>
    laurent r.2.1.val (fun x =>
    laurent r.2.2.val (fun y =>
    laurent r.1.degree (fun t =>
      (irrep q.1).m (center z * ((lower x * torus t) * upper y)) q.2.1 q.2.2)))) = _
  simp_rw [irrep_leading _ _ _ _ h]

  by_cases hn : q.1.degree = r.1.degree
  · simp only [ite_eq_left hn, map_mul_right_fun, map_mul_fun, laurent_zpow, laurent_pow,
      smul_eq_mul, Int.ofNat_inj]
    by_cases hc : q.1.centralWeight = r.1.centralWeight
    · rw [ite_eq_left hc]
      have hk : q.1.detTwist = r.1.detTwist := by unfold HighestWeight.centralWeight at hc; omega
      obtain ⟨⟨n, k⟩, a, b⟩ := r
      obtain ⟨⟨m, l⟩, i, j⟩ := q
      change m = n at hn
      change l = k at hk
      subst m; subst l
      by_cases e : i = a <;> by_cases e' : j = b <;> simp [Fin.val_inj, e, e']
    · simp [hc, show q ≠ r from fun e => hc (by rw [e])]
  · have z0 (n : ℤ) : laurent n (fun _ => 0) = 0 := map_zero (laurent n)
    simp [hn, show q ≠ r from fun e => hn (by rw [e]), z0]

theorem independent : LinearIndependent ℂ (coeffs irrep) := by
  rw [linearIndependent_iff']
  intro S c h q hq
  by_contra hc
  let T := S.filter (fun i => c i ≠ 0)
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image T (fun i => i.1.degree)
    ⟨q, Finset.mem_filter.mpr ⟨hq, hc⟩⟩
  obtain ⟨hrs, hcr⟩ := Finset.mem_filter.mp hr
  have := congrArg (test r) h
  rw [map_sum, Finset.sum_eq_single r, map_smul, test_coeff _ _ le_rfl, ite_eq_left rfl, map_zero,
    smul_eq_mul, mul_eq_zero] at this
  · have hle : r.2.2.val ≤ r.1.degree := Nat.lt_succ_iff.mp r.2.2.isLt
    exact (Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne') (this.resolve_left hcr)
  · intro i hi hne
    by_cases e : c i = 0
    · simp [e]
    · rw [map_smul, test_coeff _ _ (hmax i (Finset.mem_filter.mpr ⟨hi, e⟩)), ite_eq_right hne,
          smul_zero]
  · exact fun h => (h hrs).elim

end

end OAI.RepresentationTheory.Algebraic.GL2

/-! Spanning by coefficient functions. -/

namespace OAI.RepresentationTheory.Algebraic.GL2

noncomputable section

open scoped Classical TensorProduct
open Module

def monomialDeriv (p q : ℕ) (u w : Plane) : ℂ :=
  (p * u 0 ^ (p-1) * w 0) * u 1 ^ q + u 0 ^ p * (q * u 1 ^ (q-1) * w 1)

def veroneseDeriv (n : ℕ) (u w : Plane) : Vec n :=
  fun i => monomialDeriv (n-i.val) i.val u w

theorem veroneseDeriv_deriv (n : ℕ) (u w : Plane) (i : Fin (n+1)) :
    HasDerivAt (fun z : ℂ => veronese n (u + z • w) i) (veroneseDeriv n u w i) 0 := by
  have h (a : Fin 2) : HasDerivAt (fun z : ℂ => u a + z * w a) (w a) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const (w a)).const_add (u a)
  simpa only [veronese, veroneseDeriv, monomialDeriv, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    zero_mul, add_zero] using ((h 0).fun_pow (n-i.val)).fun_mul ((h 1).fun_pow i.val)

theorem symmetricPower_veroneseDeriv (n : ℕ) (g : M) (u w : Plane) :
    (symmetricPower n g).mulVec (veroneseDeriv n u w) = veroneseDeriv n (g.mulVec u)
      (g.mulVec w) := by
  ext i
  have : HasDerivAt (fun z : ℂ => (symmetricPower n g).mulVec (veronese n (u + z • w)) i)
      ((symmetricPower n g).mulVec (veroneseDeriv n u w) i) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (veroneseDeriv_deriv n u w j).const_mul (symmetricPower n g i j))
  simp only [symmetricPower_veronese, Matrix.mulVec_add, Matrix.mulVec_smul] at this
  exact this.unique (veroneseDeriv_deriv ..)

private def coefficientSpan := Submodule.span ℂ (Set.range (coeffs irrep))

private theorem coeff_mem (s : HighestWeight) (i : s.idx) (v : Vec s.degree) :
    (fun g => ((irrep s).m g).mulVec v i) ∈ coefficientSpan := by
  suffices (∑ j, v j • coeffs irrep ⟨s, i, j⟩) ∈ coefficientSpan by
    convert this using 1
    ext
    simp [coeffs, Matrix.mulVec, dotProduct, mul_comm]
  exact Submodule.sum_mem _ fun j _ =>
    coefficientSpan.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)

private theorem veroneseDeriv_mem (k : ℤ) (n : ℕ) (i : Fin (n+1)) (u w : Plane) :
    (fun g : G => det g ^ k * veroneseDeriv n (g.val.mulVec u) (g.val.mulVec w) i) ∈
      coefficientSpan := by
  simpa only [irrep, Matrix.smul_mulVec, symmetricPower_veroneseDeriv, Pi.smul_apply, smul_eq_mul]
    using coeff_mem ⟨n, k⟩ i (veroneseDeriv n u w)

def monomial (p q : ℕ) (u : Plane) : ℂ := u 0 ^ p * u 1 ^ q

def wedge (u w : Plane) : ℂ := u 0 * w 1 - u 1 * w 0

theorem wedge_mulVec (g : G) (u w : Plane) :
    wedge (g.val.mulVec u) (g.val.mulVec w) = det g * wedge u w := by
  change _ = g.val.det * _
  simp only [wedge, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem exchange_zero (p q : ℕ) (u w : Plane) :
    ((p : ℂ)+q+1) * (w 0 * monomial p q u) =
      monomialDeriv (p+1) q u w - q * wedge u w * monomial p (q-1) u := by
  cases q <;> simp [monomialDeriv, monomial, wedge, pow_succ] <;> ring

theorem exchange_one (p q : ℕ) (u w : Plane) :
    ((p : ℂ)+q+1) * (w 1 * monomial p q u) =
      monomialDeriv p (q+1) u w + p * wedge u w * monomial (p-1) q u := by
  cases p <;> simp [monomialDeriv, monomial, wedge, pow_succ] <;> ring

private theorem monomial_mem (k : ℤ) (p q : ℕ) (u : Plane) :
    (fun g : G => det g ^ k * monomial p q (g.val.mulVec u)) ∈ coefficientSpan := by
  have h := coeff_mem ⟨p+q, k⟩ ⟨q, by change q < p+q+1; omega⟩ (veronese (HighestWeight.degree ⟨p+q, k⟩) u)
  simp only [irrep, Matrix.smul_mulVec, symmetricPower_veronese] at h
  simpa only [Pi.smul_apply, smul_eq_mul, veronese, monomial, Nat.add_sub_cancel] using h

private theorem monomialDeriv_mem (k : ℤ) (p q : ℕ) (u w : Plane) :
    (fun g : G => det g ^ k * monomialDeriv p q (g.val.mulVec u) (g.val.mulVec w)) ∈
      coefficientSpan := by
  simpa only [veroneseDeriv, Nat.add_sub_cancel] using veroneseDeriv_mem k (p+q) ⟨q, by omega⟩ u w

private theorem mul_monomial_mem (k : ℤ) (p q : ℕ) (u w : Plane) (a : Fin 2) :
    (fun g : G => det g ^ k * (g.val.mulVec w a * monomial p q (g.val.mulVec u))) ∈
      coefficientSpan := by
  apply (coefficientSpan.smul_mem_iff (show (p : ℂ)+q+1 ≠ 0 by
    exact_mod_cast (Nat.succ_ne_zero (p+q)))).mp
  revert a
  rw [Fin.forall_fin_two]
  constructor
  · convert coefficientSpan.sub_mem (monomialDeriv_mem k (p+1) q u w) (coefficientSpan.smul_mem ((q : ℂ)*wedge u w)
      (monomial_mem (k+1) p (q-1) u)) using 1
    ext g
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zpow_add₀ (det_ne g), zpow_one]
    rw [mul_left_comm, exchange_zero, wedge_mulVec]
    ring
  · convert coefficientSpan.add_mem (monomialDeriv_mem k p (q+1) u w) (coefficientSpan.smul_mem ((p : ℂ)*wedge u w)
      (monomial_mem (k+1) (p-1) q u)) using 1
    ext g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zpow_add₀ (det_ne g), zpow_one]
    rw [mul_left_comm, exchange_one, wedge_mulVec]
    ring

private theorem mul_f_mem (d : ℤ) (a b : Fin 2) {f : G → ℂ} (hf : f ∈ coefficientSpan) :
    (fun g : G => (det g ^ d * g.val a b) * f g) ∈ coefficientSpan := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨s, i, j⟩, rfl⟩ := h
    suffices ∀ v : Vec s.degree,
        (fun g : G => (det g ^ d * g.val a b) * ((irrep s).m g).mulVec v i) ∈ coefficientSpan by
      simpa [Matrix.mulVec_single, coeffs] using this (Pi.single j 1)
    intro v
    have hv : v ∈ Submodule.span ℂ (Set.range (veronese s.degree)) := by rw [veronese_span]; trivial
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, rfl⟩ := h
      convert mul_monomial_mem (d+s.detTwist) (s.degree-i.val) i.val u (Pi.single b 1) a using 1
      ext g
      rw [irrep_veronese]
      simp [Matrix.mulVec_single, zpow_add₀ (det_ne g), monomial, veronese]
      ring
    | zero =>
      simp only [Matrix.mulVec_zero, Pi.zero_apply, mul_zero]
      exact coefficientSpan.zero_mem
    | add _ _ _ _ ih ih' =>
      simp only [Matrix.mulVec_add, Pi.add_apply, mul_add]
      exact coefficientSpan.add_mem ih ih'
    | smul c _ _ ih =>
      simp only [Matrix.mulVec_smul, Pi.smul_apply, mul_smul_comm]
      exact coefficientSpan.smul_mem c ih
  | zero => simp only [Pi.zero_apply, mul_zero]; exact coefficientSpan.zero_mem
  | add _ _ _ _ ih ih' => simp only [Pi.add_apply, mul_add]; exact coefficientSpan.add_mem ih ih'
  | smul c _ _ ih => simp only [Pi.smul_apply, mul_smul_comm]; exact coefficientSpan.smul_mem c ih

private theorem inv_mul_f_mem (a b : Fin 2) {f : G → ℂ} (hf : f ∈ coefficientSpan) :
    (fun g : G => g.inv a b * f g) ∈ coefficientSpan := by
  have h i j : (fun g : G => ((det g)⁻¹ * g.val i j) * f g) ∈ coefficientSpan := by
    simpa using mul_f_mem (-1) i j hf
  simp only [inv_eq, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
  fin_cases a <;> fin_cases b <;> simp
  · exact h 1 1
  · exact coefficientSpan.neg_mem (h 0 1)
  · exact coefficientSpan.neg_mem (h 1 0)
  · exact h 0 0

theorem spans :
    O.toSubmodule ≤ Submodule.span ℂ (Set.range (coeffs irrep)) := by
  intro f hf
  change f ∈ O at hf
  change f ∈ coefficientSpan
  suffices ∀ f' ∈ coefficientSpan, f * f' ∈ coefficientSpan by
    have : 1 ∈ coefficientSpan := by simpa [monomial, Pi.one_def] using monomial_mem 0 0 0 0
    exact (mul_one f) ▸ ‹∀ f' ∈ coefficientSpan, f * f' ∈ coefficientSpan› 1 this
  induction hf using Algebra.adjoin_induction with
  | mem _ h =>
    intro f' hf'
    rcases h with (⟨⟨i,j⟩,rfl⟩|⟨⟨i,j⟩,rfl⟩)
    · simpa [Pi.mul_def] using mul_f_mem 0 i j hf'
    · exact inv_mul_f_mem i j hf'
  | algebraMap z => intro _ h; rw [← Algebra.smul_def]; exact coefficientSpan.smul_mem z h
  | add _ _ _ _ ih ih' => intro _ h; rw [add_mul]; exact coefficientSpan.add_mem (ih _ h) (ih' _ h)
  | mul _ _ _ _ ih ih' => intro _ h; rw [mul_assoc]; exact ih _ (ih' _ h)

end

end OAI.RepresentationTheory.Algebraic.GL2

namespace OAI.RepresentationTheory.Algebraic

noncomputable section

open scoped Classical TensorProduct
open Module

namespace GL2

def coord (p : Prop) : CoordinateRing G where
  carrier := {f | f ∈ O ∧ (p → ∀ z g, f (center z * g) = f g)}
  algebraMap_mem' c := ⟨O.algebraMap_mem c, fun _ _ _ => rfl⟩
  add_mem' hf hg :=
    ⟨O.add_mem hf.1 hg.1, fun h z g => congrArg₂ (· + ·) (hf.2 h z g) (hg.2 h z g)⟩
  mul_mem' hf hg :=
    ⟨O.mul_mem hf.1 hg.1, fun h z g => congrArg₂ (· * ·) (hf.2 h z g) (hg.2 h z g)⟩

theorem mem_coord {p : Prop} {f : G → ℂ} :
    f ∈ coord p ↔ f ∈ O ∧ (p → ∀ z g, f (center z * g) = f g) := .rfl

theorem coord_le (p : Prop) : coord p ≤ O :=
  fun _ hf => (mem_coord.mp hf).1

abbrev Label (p : Prop) := {s : HighestWeight // p → s.centralWeight = 0}

variable {p : Prop}

abbrev Label.idx (s : Label p) := s.val.idx

def simpleMat (s : Label p) : MatrixRep (coord p) s.idx where
  m := (irrep s.val).m
  one' := (irrep s.val).one'
  mul := (irrep s.val).mul
  regular i j := mem_coord.mpr ⟨(irrep s.val).regular i j, fun h z g => by
    simp only [MatrixRep.mul, irrep_center, s.property h, zpow_zero, one_smul, one_mul]⟩

private theorem spans_coord (p : Prop) :
    (coord p).toSubmodule ≤
      Submodule.span ℂ (Set.range (coeffs (simpleMat (p := p)))) := by
  let S := Submodule.span ℂ (Set.range (coeffs (simpleMat (p := p))))
  have gen (s : HighestWeight) (h : p → s.centralWeight = 0) (i j : s.idx) :
      coeffs irrep ⟨s, i, j⟩ ∈ S :=
    Submodule.subset_span ⟨⟨⟨s, h⟩, i, j⟩, rfl⟩
  by_cases hp : p
  · let L : (G → ℂ) →ₗ[ℂ] (G → ℂ) := LinearMap.pi fun g =>
      laurent 0 ∘ₗ LinearMap.pi (fun z : ℂˣ => LinearMap.proj (center z * g))
    have hl : O.toSubmodule ≤ S.comap L := by
      apply spans.trans
      rw [Submodule.span_le]
      rintro _ ⟨⟨s, i, j⟩, rfl⟩
      have e : L (coeffs irrep ⟨s, i, j⟩) =
          if s.centralWeight = 0 then coeffs irrep ⟨s, i, j⟩ else 0 := by
        ext g
        change laurent 0 (fun z => (irrep s).m (center z * g) i j) = _
        simp only [MatrixRep.mul, irrep_center, smul_mul_assoc, one_mul,
          Matrix.smul_apply, smul_eq_mul, map_mul_right_fun, laurent_zpow]
        split <;> simp [coeffs]
      change L _ ∈ S
      rw [e]
      split
      · exact gen s (fun _ => by assumption) i j
      · exact S.zero_mem
    intro f hf
    obtain ⟨hfO, hfz⟩ := mem_coord.mp hf
    have e : L f = f := by
      ext g
      change laurent 0 (fun z => f (center z * g)) = f g
      rw [show (fun z => f (center z * g)) = (fun z : ℂˣ => f g * (z : ℂ)^(0 : ℤ))
            by ext; simp [hfz hp], map_mul_fun, laurent_zpow]
      simp
    exact e ▸ (show L f ∈ S from hl hfO)
  · intro f hf
    suffices hs : Submodule.span ℂ (Set.range (coeffs irrep)) ≤ S from
      hs (spans (coord_le p hf))
    rw [Submodule.span_le]
    rintro _ ⟨⟨s, i, j⟩, rfl⟩
    exact gen s (fun h => (hp h).elim) i j

def weyl (p : Prop) : PeterWeylBasis (coord p) (Label.idx (p := p)) where
  reps := simpleMat
  independent := by
    let ι : Indices (Label.idx (p := p)) → Indices HighestWeight.idx :=
      fun r => ⟨r.1.val, r.2⟩
    have hi : Function.Injective ι := by
      rintro ⟨⟨s, h⟩, ij⟩ ⟨⟨t, h'⟩, kl⟩ e
      have : s = t := congrArg Sigma.fst e
      subst t
      have : ij = kl := by simpa [ι] using e
      subst kl
      rfl
    exact independent.comp ι hi
  spans := spans_coord p

end GL2

section

variable {G K : Type} [Group G] {O : CoordinateRing G} {I : K → Type} [∀ k, Fintype (I k)]

theorem PeterWeylBasis.reg_mul (B : PeterWeylBasis O I) :
    IsRegular (O.prod O) O (fun s => s.1 * s.2) := by
  intro f hf
  have h := B.spans hf
  clear hf
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨s, i, j⟩, rfl⟩ := h
    simp_rw [coeffs, MatrixRep.mul, Matrix.mul_apply]
    exact IsPolynomial.scalar.mp (IsPolynomial.sum fun k _ =>
      (IsPolynomial.scalar.mpr (IsRegular.fst ((B.reps s).regular i k))).mul
        (IsPolynomial.scalar.mpr (IsRegular.snd ((B.reps s).regular k j))))
  | zero => exact (O.prod O).zero_mem
  | add _ _ _ _ ih ih' => exact (O.prod O).add_mem ih ih'
  | smul c _ _ ih => exact (O.prod O).smul_mem ih c

end

namespace GL2

theorem regularCoord (p : Prop) : RegularGroup (coord p) where
  reg_mul := (weyl p).reg_mul
  reg_inv := by
    rintro f ⟨hf, hz⟩
    refine ⟨regular.reg_inv hf, fun hp z g => ?_⟩
    change f ((center z * g)⁻¹) = _
    rw [center_comm, mul_inv_rev, ← map_inv, hz hp]

def unit (p : Prop) : Label p :=
  ⟨⟨0, 0⟩, fun _ => by decide⟩

def reductive (p : Prop) : Reductive (coord p) :=
  (weyl p).reductive (regularCoord p) (unit p) 0 (fun g => by
    refine (irrep_zero g).trans ?_
    congr
    exact Subsingleton.elim ..)

variable {p : Prop} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem poly_coord {f : G → V} :
    IsPolynomial (coord p) f ↔ IsPolynomial O f ∧ (p → ∀ z g, f (center z * g) = f g) := by
  constructor
  · intro h
    refine ⟨h.mono (coord_le p), fun hp z g => ?_⟩
    exact dual_ext fun l => (mem_coord.mp (IsPolynomial.scalar.mp (h.map l))).2 hp z g
  · rintro ⟨h, e⟩
    exact (h.mono le_top).of_dual fun l => mem_coord.mpr
      ⟨IsPolynomial.scalar.mp (h.map l), fun hp z g => congrArg l (e hp z g)⟩

theorem poly_coord_smul {f : G → V} :
    IsPolynomial (coord p) f ↔ IsPolynomial O f ∧
      (p → ∀ (g k : G) (z : ℂ), g.val = z • k.val → f g = f k) := by
  rw [poly_coord]
  refine and_congr_right fun _ => forall_congr' fun _ => ⟨?_, ?_⟩
  · intro h g k z e
    have hz : z ≠ 0 := fun h0 => (det_ne g) (by
      change g.val.det = 0
      rw [e, h0, zero_smul, Matrix.det_zero])
    rw [show g = center (Units.mk0 z hz) * k by
      apply Units.ext
      rw [Units.val_mul, center_val, smul_mul_assoc, one_mul, e]
      rfl]
    apply h
  · intro h z g
    exact h _ _ z (by rw [Units.val_mul, center_val, smul_mul_assoc, one_mul])

abbrev simple (s : Label p) : RationalRep (coord p) (s.idx → ℂ) :=
  (weyl p).simple s

theorem simple_act (s : Label p) (g : G) :
    simple s g = Matrix.toLin' ((irrep s.val).m g) := rfl

theorem simple_unit (p : Prop) (g : G) :
    simple (unit p) g = LinearMap.id := by
  rw [simple_act]
  have e : (irrep (unit p).val).m g = 1 := irrep_zero g
  rw [e]
  simp

end GL2

end

end OAI.RepresentationTheory.Algebraic

/-! Character on the torus detects multiplicities of simples. -/

namespace OAI.RepresentationTheory.Algebraic.GL2

noncomputable section

open scoped Classical TensorProduct
open Module

variable {p : Prop}

theorem char_simple (s : Label p) (z t : ℂˣ) :
    (simple s).char (center z * torus t) =
      (z : ℂ)^s.val.centralWeight * ∑ i : s.idx, (t : ℂ)^s.val.weight i := by
  unfold RationalRep.char
  rw [simple_act, Matrix.trace_toLin'_eq, MatrixRep.mul, irrep_center, irrep_torus,
    smul_mul_assoc, one_mul, Matrix.trace_smul, Matrix.trace_diagonal]
  rfl

/-- Laurent coefficient extraction, weight n minus weight n+2. -/
def coeffDifference (n : ℕ) : Dual ℂ (ℂˣ → ℂ) :=
  laurent n - laurent ((n : ℤ)+2)

theorem coeffDifference_zpow (n : ℕ) (j : ℤ) :
    coeffDifference n (fun z => (z : ℂ)^j) =
      (if j = n then 1 else 0) - (if j = (n : ℤ)+2 then 1 else 0) := by
  simp [coeffDifference]

theorem coeffDifference_irrep (n : ℕ) (s : HighestWeight) :
    coeffDifference n (fun t => ∑ i : s.idx, (t : ℂ)^s.weight i) = if s.degree =
      n then 1 else 0 := by
  simp only [map_sum_fun, coeffDifference_zpow, HighestWeight.weight, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ]
  conv_lhs => rhs; rw [Fin.sum_univ_castSucc]
  have tail : (s.degree:ℤ) - 2*s.degree ≠ (n:ℤ)+2 := by omega
  have shift (i : Fin s.degree) :
      (s.degree : ℤ) - 2*(i.succ.val : ℤ) = n ↔ (s.degree : ℤ) - 2*(i.castSucc.val : ℤ) = n+2 := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
  simp_rw [shift]
  simp [tail]

def extract (s : HighestWeight) : Dual ℂ (G → ℂ) :=
  laurent s.centralWeight ∘ₗ LinearMap.pi (fun z =>
    coeffDifference s.degree ∘ₗ LinearMap.pi (fun t => LinearMap.proj (center z * torus t)))

theorem extract_apply (s : HighestWeight) (f : G → ℂ) :
    extract s f = laurent s.centralWeight (fun z =>
      coeffDifference s.degree (fun t => f (center z * torus t))) := rfl

theorem extract_simple (s r : Label p) :
    extract s.val (simple r).char = if r = s then 1 else 0 := by
  simp only [extract_apply, char_simple, map_mul_fun, coeffDifference_irrep, smul_eq_mul,
    map_mul_right_fun, laurent_zpow]
  by_cases e : r = s
  · subst r; simp
  by_cases en : r.val.degree = s.val.degree
  · have ec : r.val.centralWeight ≠ s.val.centralWeight := by
      intro hc
      have ek : r.val.detTwist = s.val.detTwist := by unfold HighestWeight.centralWeight at hc; omega
      apply e
      apply Subtype.ext
      cases r; cases s
      rename_i r _ s _
      cases r; cases s
      simp_all
    simp [ec, e]
  · simp [en, e]

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : RationalRep (coord p) V) (σ : RationalRep (coord p) W)

/-- Multiplicity formula. -/
theorem extract_char (s : Label p) :
    extract s.val ρ.char = (finrank ℂ ((simple s).hom ρ) : ℂ) :=
  (weyl p).on_char ρ s (extract s.val) (extract_simple s)

theorem extract_invariants :
    extract ⟨0, 0⟩ ρ.char = (finrank ℂ ρ.invariants : ℂ) := by
  rw [← (reductive p).mean_char ρ]
  change extract (unit p).val ρ.char = (weyl p).moment ⟨unit p, 0, 0⟩ ρ.char
  rw [PeterWeylBasis.moment_char, ite_eq_left rfl]
  exact extract_char ρ (unit p)

theorem multiplicity_eq (s : Label p)
    (hs : ∀ z t, ρ.char (center z * torus t) = σ.char (center z * torus t)) :
    finrank ℂ ((simple s).hom ρ) = finrank ℂ ((simple s).hom σ) := by
  apply Nat.cast_injective (R := ℂ)
  simp [← extract_char, extract_apply, hs]

/-- Equality of character on scalar-times-SL-torus gives isomorphism. -/
theorem exists_equiv
    (h : ∀ z t, ρ.char (center z * torus t) = σ.char (center z * torus t)) :
    ∃ e : V ≃ₗ[ℂ] W, ρ.Intertwines σ e.toLinearMap :=
  ⟨_, (weyl p).maps_liftEquiv ρ σ
    (fun s => LinearEquiv.ofFinrankEq _ _ (multiplicity_eq ρ σ s h))⟩

theorem simple_summand (s : Label p) (h : extract s.val ρ.char ≠ 0) :
    ∃ i j, (simple s).Intertwines ρ i ∧ ρ.Intertwines (simple s) j ∧ j ∘ₗ i = LinearMap.id := by
  rw [extract_char, Ne, Nat.cast_eq_zero, finrank_zero_iff, not_subsingleton_iff_nontrivial] at h
  obtain ⟨x, hx⟩ := exists_ne (0 : (simple s).hom ρ)
  obtain ⟨j, hj, e⟩ := (reductive p).retraction (RationalRep.maps_hom x)
    ((weyl p).simple_injective ρ (RationalRep.maps_hom x) (fun h => hx (Subtype.ext h)))
  exact ⟨_, j, RationalRep.maps_hom x, hj, e⟩

end

end OAI.RepresentationTheory.Algebraic.GL2

/-! Multiplicities for tensor powers. -/

namespace OAI.RepresentationTheory.Algebraic.GL2

noncomputable section

open scoped Classical TensorProduct
open Module

theorem laurent_power (N m : ℕ) :
    laurent (2*(m : ℤ)-N) (fun t => ((t : ℂ)+(t : ℂ)⁻¹)^N) = (N.choose m : ℂ) := by
  have e (t : ℂˣ) :
      ((t : ℂ)+(t : ℂ)⁻¹)^N =
        ∑ j ∈ Finset.range (N+1), (t : ℂ)^(2*(j : ℤ)-N) * N.choose j := by
    rw [add_pow]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [show 2*(j : ℤ)-N = j + -((N-j : ℕ) : ℤ) by omega, zpow_add₀ t.ne_zero, zpow_neg]
    simp
  simp only [e, map_sum_fun, map_mul_right_fun, laurent_zpow, smul_eq_mul]
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hj
    rw [ite_eq_right (by omega), mul_zero]
  · intro hm
    rw [Nat.choose_eq_zero_of_lt (by simp at hm; omega)]
    simp

theorem ballot_pos (N m : ℕ) (h₁ : N ≤ 2*m) (h₂ : m ≤ N) :
    N.choose (m+1) < N.choose m := by
  apply lt_of_mul_lt_mul_right (a := m+1)
  · rw [Nat.choose_succ_right_eq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos h₂)
  · omega

theorem ballot_le (N m : ℕ) (h : N ≤ 2*m) :
    N.choose (m+1) ≤ N.choose m := by
  by_cases hm : m ≤ N
  · exact (ballot_pos N m h hm).le
  · rw [Nat.choose_eq_zero_of_lt (show N < m+1 by omega)]
    omega

theorem coeffDifference_power (N n m : ℕ) (hm : 2*m = N+n) :
    coeffDifference n (fun t => ((t : ℂ)+(t : ℂ)⁻¹)^N) =
      ((N.choose m - N.choose (m+1) : ℕ) : ℂ) := by
  rw [Nat.cast_sub (ballot_le N m (by omega)), coeffDifference, LinearMap.sub_apply]
  rw [show (n:ℤ)+2 = 2*((m+1:ℕ) : ℤ)-N by omega,
    show (n:ℤ) = 2*(m:ℤ)-N by omega, laurent_power, laurent_power]

theorem extract_power (s : HighestWeight) (N : ℕ) (c : ℤ) (f : G → ℂ)
    (h : ∀ z t, f (center z * torus t) = (z : ℂ)^c * ((t : ℂ)+(t : ℂ)⁻¹)^N) :
    extract s f = if s.centralWeight = c then coeffDifference s.degree
      (fun t => ((t : ℂ)+(t : ℂ)⁻¹)^N) else 0 := by
  simp only [extract_apply, h, map_mul_fun, smul_eq_mul, map_mul_right_fun, laurent_zpow]
  simp only [eq_comm (a := c)]
  split <;> simp

end

end OAI.RepresentationTheory.Algebraic.GL2
