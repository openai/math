module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import OAI.NumberTheory.Transcendence.Geo.An.LinearPencil
import Mathlib.Analysis.Complex.Polynomial.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.HigherPeriods

open Groups Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
open Function (Injective Surjective Bijective)

abbrev Mat (ι : Type) := Matrix ι ι ℂ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev sl (ι : Type) [Fintype ι] [DecidableEq ι] : LieSubalgebra ℂ (Mat ι) :=
  LieAlgebra.SpecialLinear.sl ι ℂ

lemma mem_sl {A : Mat ι} : A ∈ sl ι ↔ A.trace = 0 := Iff.rfl

/-! ## Simplicity

Adapted from Exponential.Flow.Plane.SL (over ℝ).
-/

/-- Matrix unit. -/
def e (i j : ι) : Mat ι := single i j 1

/-- Difference of two diagonal units. -/
def hdiag (i j : ι) : Mat ι := e i i - e j j

lemma e_mem {i j : ι} (hij : i ≠ j) : e i j ∈ sl ι :=
  mem_sl.mpr (trace_single_eq_of_ne _ _ _ hij)

lemma hdiag_mem (i j : ι) : hdiag i j ∈ sl ι := by
  simp [mem_sl, hdiag, e]

lemma sl_le (K : Submodule ℂ (Mat ι))
    (he : ∀ i j, i ≠ j → e i j ∈ K) (hd : ∀ i j, hdiag i j ∈ K) :
    (sl ι).toSubmodule ≤ K := by
  cases isEmpty_or_nonempty ι
  · exact fun x _ => Subsingleton.elim (0 : Mat ι) x ▸ K.zero_mem
  inhabit ι
  let k : ι := default
  have h (x : Mat ι) : x - x.trace • e k k ∈ K := by
    induction x using Matrix.induction_on with
    | h_add a b ha hb =>
      rw [trace_add, add_smul, add_sub_add_comm]
      exact K.add_mem ha hb
    | h_std_basis i j a =>
      by_cases hij : i = j
      · subst j
        simpa [hdiag, smul_sub, e, smul_single] using K.smul_mem a (hd i k)
      · rw [trace_single_eq_of_ne _ _ _ hij, zero_smul, sub_zero]
        simpa [e, smul_single] using K.smul_mem a (he i j hij)
  exact fun x hx => by simpa [mem_sl.mp hx] using h x

lemma mul_e_e (i j k : ι) : e i j * e j k = e i k := by
  simp [e, single_mul_single_same]

lemma mul_e_e_of_ne (i : ι) {j k : ι} (h : j ≠ k) (l : ι) : e i j * e k l = 0 :=
  single_mul_single_of_ne _ _ _ _ h _

lemma lie_e_e {i k : ι} (hik : i ≠ k) (j : ι) : ⁅e i j, e j k⁆ = e i k := by
  rw [Ring.lie_def, mul_e_e, mul_e_e_of_ne _ hik.symm, sub_zero]

lemma lie_e_flip (i j : ι) : ⁅e i j, e j i⁆ = hdiag i j := by
  rw [Ring.lie_def, mul_e_e, mul_e_e, hdiag]

lemma lie_hdiag_e {i j : ι} (hij : i ≠ j) : ⁅hdiag i j, e i j⁆ = (2 : ℂ) • e i j := by
  rw [hdiag, sub_lie, lie_e_e hij, ← lie_skew (e j j) (e i j), lie_e_e hij,
    sub_neg_eq_add, two_smul ℂ]

lemma lie_twice_e {i j : ι} (hij : i ≠ j) (A : Mat ι) :
    ⁅e i j, ⁅A, e i j⁆⁆ = (2 * A j i) • e i j := by
  rw [Ring.lie_def, Ring.lie_def, mul_sub, sub_mul, ← mul_assoc (e i j),
    ← mul_assoc (e i j), mul_assoc A, mul_e_e_of_ne _ hij.symm]
  simp [e, single_mul_mul_single, mul_smul, two_smul ℂ, smul_single]

lemma sl_le_lie (K : LieSubalgebra ℂ (Mat ι))
    (he : ∀ i j, i ≠ j → e i j ∈ K) : sl ι ≤ K :=
  sl_le K.toSubmodule he fun i j => by
    change hdiag i j ∈ K
    by_cases hij : i = j
    · simp [hdiag, hij]
    · rw [← lie_e_flip]
      exact K.lie_mem (he i j hij) (he j i (Ne.symm hij))

lemma simple_aux [Nonempty ι] (K : LieSubalgebra ℂ (Mat ι)) (hle : K ≤ sl ι)
    (h : ∀ {A B}, A ∈ sl ι → B ∈ K → ⁅A, B⁆ ∈ K) (hne : ¬ sl ι ≤ K) :
    ∀ A ∈ K, A = 0 := by
  have h' {A B} (ha : A ∈ K) (hb : B ∈ sl ι) : ⁅A, B⁆ ∈ K :=
    lie_skew A B ▸ K.neg_mem (h hb ha)
  have isolate {A} (ha : A ∈ K) {i j : ι} (hij : i ≠ j) (hn : A i j ≠ 0) : e j i ∈ K := by
    have hx := h (e_mem hij.symm) (h' ha (e_mem hij.symm))
    rw [lie_twice_e hij.symm] at hx
    exact (K.toSubmodule.smul_mem_iff (mul_ne_zero two_ne_zero hn)).mp hx
  have flip {i j : ι} (hij : i ≠ j) (he : e i j ∈ K) : e j i ∈ K :=
    isolate he hij (by simp [e])
  have spread {i j k : ι} (he : e i j ∈ K) (hik : i ≠ k) : e i k ∈ K := by
    by_cases hjk : j = k
    · exact hjk ▸ he
    rw [← lie_e_e hik j]
    exact h' he (e_mem hjk)
  have off {A} (ha : A ∈ K) {i j : ι} (hij : i ≠ j) : A i j = 0 := by
    by_contra hn
    have he := isolate ha hij hn
    refine hne (sl_le_lie K fun k l hkl => ?_)
    by_cases hjk : j = k
    · subst k
      exact spread he hkl
    exact spread (flip hjk (spread he hjk)) hkl
  intro A ha
  have eq (i j : ι) : A i i = A j j := by
    by_cases hij : i = j
    · rw [hij]
    have hh := off (h' ha (e_mem hij)) hij
    rwa [Ring.lie_def, e, Matrix.sub_apply, mul_single_apply_same, single_mul_apply_same,
      one_mul, mul_one, sub_eq_zero] at hh
  ext i j
  by_cases hij : i = j
  · subst j
    have hz : ∑ _k : ι, A i i = 0 := by
      rw [← mem_sl.mp (hle ha), trace]
      exact Finset.sum_congr rfl (fun k _ => eq i k)
    simpa [nsmul_eq_mul, Fintype.card_ne_zero] using hz
  exact off ha hij

lemma simple [Nontrivial ι] : LieAlgebra.IsSimple ℂ (sl ι) := by
  constructor
  · intro I
    let K := (LieIdeal.toLieSubalgebra _ _ I).map (sl ι).incl
    by_cases h : sl ι ≤ K
    · right
      refine top_unique fun x _ => ?_
      obtain ⟨y, hy, he⟩ := h x.property
      exact (show y = x from Subtype.ext he) ▸ hy
    left
    have kz : ∀ A ∈ K, A = 0 := by
      refine simple_aux K ?_ ?_ h
      · rintro _ ⟨x, _, rfl⟩
        exact x.property
      · rintro A _ ha ⟨x, hx, rfl⟩
        exact ⟨⁅(⟨A,ha⟩ : sl ι), x⁆, I.lie_mem hx, rfl⟩
    exact bot_unique fun x hx =>
      (LieSubmodule.mem_bot _).mpr (Subtype.ext (kz _ ⟨x, hx, rfl⟩))
  · exact LieAlgebra.SpecialLinear.sl_non_abelian _ _ Fintype.one_lt_card


section Projection

variable [Nonempty ι]

lemma dim_sl (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    1 + Module.finrank ℂ (sl ι) = Fintype.card ι ^ 2 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hr : (traceLinearMap ι ℂ ℂ).range = ⊤ :=
    LinearMap.range_eq_top.mpr fun z => ⟨single i i z, trace_single_eq_same ..⟩
  have h := (traceLinearMap ι ℂ ℂ).finrank_range_add_finrank_ker
  rw [hr, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one] at h
  rw [pow_two]
  exact h

/-- Traceless projection. -/
def slim : Mat ι →ₗ⁅ℂ⁆ sl ι where
  toFun x := ⟨x - (x.trace / Fintype.card ι) • 1, mem_sl.mpr (by
    rw [trace_sub, trace_smul, trace_one, smul_eq_mul, div_mul_cancel₀, sub_self]
    exact_mod_cast Fintype.card_ne_zero)⟩
  map_add' x y := Subtype.ext (by
    change (_ - _) = (_ - _) + (_ - _)
    rw [trace_add, add_div, add_smul, add_sub_add_comm])
  map_smul' c x := Subtype.ext (by
    change (_ - _) = c • (_ - _)
    rw [trace_smul, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub])
  map_lie' {x y} := Subtype.ext (by
    change (_ - _) = ⁅(_ - _), (_ - _)⁆
    rw [LieAlgebra.matrix_trace_commutator_zero, zero_div, zero_smul, sub_zero]
    simp [lie_sub, sub_lie, lie_smul, smul_lie]
    simp [Ring.lie_def])

lemma slim_val (x : Mat ι) :
    (slim x).val = x - (x.trace / Fintype.card ι) • 1 := rfl

lemma slim_mem {x : Mat ι} (h : x ∈ sl ι) : (slim x).val = x := by
  simp [slim_val, mem_sl.mp h]

lemma slim_id (x : sl ι) : slim x.val = x :=
  Subtype.ext (slim_mem x.property)

end Projection

/-! ## The negative transpose involution -/

/-- Negative transpose. -/
def nt : Mat ι →ₗ⁅ℂ⁆ Mat ι where
  toFun x := -xᵀ
  map_add' := by simp [add_comm]
  map_smul' := by simp
  map_lie' := by simp [Ring.lie_def]

lemma nt_apply (x : Mat ι) : nt x = -xᵀ := rfl
lemma nt_nt (x : Mat ι) : nt (nt x) = x := by simp [nt_apply]
lemma nt_e (a b : ι) : nt (e a b) = -e b a := by simp [nt_apply, e]
lemma nt_mem {x : Mat ι} (h : x ∈ sl ι) : nt x ∈ sl ι := by
  simp [nt_apply, mem_sl, mem_sl.mp h]

/-! ## Classification of isomorphisms

Here's an elementary argument. Let sl in dimension d (≥2)
act generally with full image mod scalars in another space of
dimension d. Keep an action L of matrices using projection to sl.
Choose a common eigenvector v of all diagonal matrices.

First observation: for a diagonal projection p (diagonal entries
all 0 or 1), ad(p) satisfies ad(p)^3=ad(p); hence ad(L(p)) satisfies
the same on **all** matrices (by fullness). Thus no two eigenvalues
of L(p) can differ by two.

Second: consider edges (a,b) with a ≠ b for which L(e_ab)v ≠ 0.
This is also an eigenvector of p, with weight shifted by p_a − p_b.
If (a',b') is another such edge, then either a=a' or b=b' — otherwise
choose p giving weight shifts of 1 and −1. It follows that the edges
are all in one row or one column.

Thus, up to negative transpose, they're all in column j say. We then
have a basis consisting of v and v_i=L(e_ij)v (i≠j), by fullness,
as applying all L(e_ab) to v gives vectors in the span.
L(e_kj)v_i=0 (again a potential weight difference of two).
L(e_jk)v_i computed by commutator is a scalar times v for k=i and
zero otherwise. The scalar is then forced to be 1 by double commutator.
So in this basis L acts as identity on e_ij, e_ji, hence on sl.
-/

namespace Classification

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma act_full (v w : κ → ℂ) (h : v ≠ 0) : ∃ A : Mat κ, A *ᵥ v = w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change v i ≠ 0 at hi
  refine ⟨vecMulVec w (Pi.single i (v i)⁻¹), ?_⟩
  simp [vecMulVec_mulVec, hi]

lemma lie_apply (A B : Mat κ) (v : κ → ℂ) :
    ⁅A,B⁆ *ᵥ v = A *ᵥ B *ᵥ v - B *ᵥ A *ᵥ v := by
  rw [Ring.lie_def, sub_mulVec, mulVec_mulVec, mulVec_mulVec]

lemma no_gap {A : Mat κ} (h : ∀ B : Mat κ, ⁅A,⁅A,⁅A,B⁆⁆⁆ = ⁅A,B⁆)
    {u v : κ → ℂ} {z : ℂ}
    (hu : A *ᵥ u = z • u) (hv : A *ᵥ v = (z+2) • v)
    (hne : u ≠ 0) : v = 0 := by
  obtain ⟨B,hB⟩ := act_full u v hne
  have step (C : Mat κ) (t : ℂ) (hc : C *ᵥ u = t • v) :
      ⁅A,C⁆ *ᵥ u = (2*t) • v := by
    rw [lie_apply, hc, hu, mulVec_smul, mulVec_smul, hc, hv,
      smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring
  have s := step B 1 (by rw [one_smul, hB])
  have e := step _ _ (step _ _ s)
  rw [h, s, ← sub_eq_zero, ← sub_smul] at e
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

variable (L : Mat ι →ₗ⁅ℂ⁆ Mat κ)

def Full : Prop := ∀ A : Mat κ, ∃ X c, A = L X + (c : ℂ) • 1

lemma diag_lie_apply (p : ι → ℂ) (A : Mat ι) (a b : ι) :
    ⁅diagonal p,A⁆ a b = (p a - p b) * A a b := by
  rw [Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal, sub_mul, mul_comm (p b)]

lemma diag_lie_e (p : ι → ℂ) (a b : ι) :
    ⁅diagonal p,e a b⁆ = (p a - p b) • e a b := by
  ext x y
  rw [diag_lie_apply, Matrix.smul_apply, e, single_apply]
  split
  · next h => obtain ⟨rfl,rfl⟩ := h; rfl
  · simp

lemma diag_ad (h : Full L) (p : ι → ℂ) (hp : ∀ a, p a = 0 ∨ p a = 1) :
    ∀ B : Mat κ, ⁅L (diagonal p),⁅L (diagonal p),⁅L (diagonal p),B⁆⁆⁆ = ⁅L (diagonal p),B⁆ := by
  intro B
  obtain ⟨A,c,rfl⟩ := h B
  rw [lie_add, lie_smul, show ⁅L (diagonal p),(1 : Mat κ)⁆ = 0 from by simp [Ring.lie_def],
    smul_zero, add_zero, ← L.map_lie, ← L.map_lie, ← L.map_lie]
  congr 1
  ext a b
  rw [diag_lie_apply, diag_lie_apply, diag_lie_apply]
  rcases hp a with h|h <;> rcases hp b with h'|h' <;> simp [h,h']

def WeightVec (v : κ → ℂ) : Prop :=
  ∀ p : ι → ℂ, ∃ c : ℂ, L (diagonal p) *ᵥ v = c • v

lemma weight_exists [Nonempty κ] : ∃ v ≠ 0, WeightVec L v := by
  refine Module.End.exists_joint_eigenvector
    (fun p => toLinAlgEquiv' (L (diagonal p))) ?_
  intro p q
  refine Commute.map ?_ _
  have : ⁅diagonal p,diagonal q⁆ = 0 := by
    simp [Ring.lie_def, diagonal_mul_diagonal, mul_comm]
  apply sub_eq_zero.mp
  rw [← Ring.lie_def, ← L.map_lie, this, map_zero]

variable {v : κ → ℂ}

lemma shift {p : ι → ℂ} {z : ℂ} (h : L (diagonal p) *ᵥ v = z • v)
    (a b : ι) :
    L (diagonal p) *ᵥ L (e a b) *ᵥ v = (z + (p a - p b)) • (L (e a b) *ᵥ v) := by
  rw [add_comm, add_smul, ← mulVec_smul _ z, ← h, ← sub_eq_iff_eq_add,
    ← lie_apply, ← L.map_lie, diag_lie_e, map_smul, smul_mulVec]

def Edge (v : κ → ℂ) (a b : ι) : Prop := a ≠ b ∧ L (e a b) *ᵥ v ≠ 0

lemma edges_meet (h : Full L) (hv : WeightVec L v)
    {a b c d : ι} (h₁ : Edge L v a b) (h₂ : Edge L v c d) :
    a = c ∨ b = d := by
  by_contra! hne
  let p (i : ι) : ℂ := if i = c ∨ i = b then 1 else 0
  obtain ⟨_,hz⟩ := hv p
  apply h₂.2
  refine no_gap (diag_ad L h p (by intro; unfold p; split <;> simp)) (shift L hz a b) ?_ h₁.2
  rw [shift L hz]
  congr 1
  simp [p, hne.1, h₁.1, hne.2.symm, h₂.1.symm]
  ring

lemma twice (h : Full L) (hv : WeightVec L v) (hne : v ≠ 0)
    {a b j : ι} (ha : a ≠ j) (hb : b ≠ j) :
    L (e a j) *ᵥ L (e b j) *ᵥ v = 0 := by
  let p (i : ι) : ℂ := if i = j then 0 else 1
  obtain ⟨_,hz⟩ := hv p
  refine no_gap (diag_ad L h p (by intro; unfold p; split <;> simp)) hz ?_ hne
  rw [shift L (shift L hz b j)]
  congr 1
  simp [p, ha, hb]
  ring

lemma star [Nonempty ι] (h : Full L) (hv : WeightVec L v) :
    (∃ j, ∀ a b, Edge L v a b → b = j) ∨ (∃ j, ∀ a b, Edge L v a b → a = j) := by
  by_cases hem : ∃ a b, Edge L v a b
  · obtain ⟨a,b,hab⟩ := hem
    by_cases ht : ∀ c d, Edge L v c d → d = b
    · exact .inl ⟨b,ht⟩
    push Not at ht
    obtain ⟨c,d,hcd,hne⟩ := ht
    obtain rfl := (edges_meet L h hv hcd hab).resolve_right hne
    refine .inr ⟨c,fun x y hxy => ?_⟩
    exact (edges_meet L h hv hxy hab).elim id fun hy =>
      (edges_meet L h hv hxy hcd).resolve_right (fun hy' => hne (hy'.symm.trans hy))
  exact .inl ⟨Classical.ofNonempty,fun a b h => (hem ⟨a,b,h⟩).elim⟩

lemma eigen_e (hv : WeightVec L v) (a : ι) : ∃ z : ℂ, L (e a a) *ᵥ v = z • v := by
  rw [e, ← diagonal_single]
  exact hv _

/-- The would-be basis. -/
def F (v : κ → ℂ) (j : ι) : Matrix κ ι ℂ :=
  .of fun b a => (if a = j then v else L (e a j) *ᵥ v) b

lemma F_single (j a : ι) :
    F L v j *ᵥ Pi.single a 1 = if a = j then v else L (e a j) *ᵥ v :=
  mulVec_single_one ..

section Column

variable (h : Full L) (hv : WeightVec L v) (hne : v ≠ 0)
variable (hc : Fintype.card ι = Fintype.card κ) {j : ι}
variable (col : ∀ {a b}, a ≠ b → b ≠ j → L (e a b) *ᵥ v = 0)
include h hv hne hc col

lemma bij : Bijective (F L v j).mulVec := by
  let U := (F L v j).mulVecLin.range
  suffices hs : Surjective (F L v j).mulVecLin from
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using hc)).mpr hs, hs⟩
  have vU : v ∈ U := ⟨_,(F_single L j j).trans (ite_eq_left rfl)⟩
  have ee (a b) : L (e a b) *ᵥ v ∈ U := by
    by_cases hab : a = b
    · subst b
      obtain ⟨z,hz⟩ := eigen_e L hv a
      exact hz.symm ▸ U.smul_mem _ vU
    by_cases hb : b = j
    · subst b
      exact ⟨_,(F_single L j a).trans (ite_eq_right hab)⟩
    rw [col hab hb]
    exact U.zero_mem
  have all (X : Mat ι) : L X *ᵥ v ∈ U := by
    have : Nonempty ι := ⟨j⟩
    induction X using Matrix.induction_on with
    | h_add X Y hx hy =>
      rw [map_add, add_mulVec]
      exact U.add_mem hx hy
    | h_std_basis a b z =>
      rw [show single a b z = z • e a b by simp [e, smul_single], map_smul, smul_mulVec]
      exact U.smul_mem _ (ee a b)
  intro w
  obtain ⟨A,rfl⟩ := act_full v w hne
  obtain ⟨X,z,rfl⟩ := h A
  rw [add_mulVec, smul_mulVec, one_mulVec]
  exact U.add_mem (all X) (U.smul_mem _ vU)

lemma flip {a : ι} (ha : a ≠ j) :
    L (e j a) *ᵥ L (e a j) *ᵥ v = v := by
  have hm : L (e a j) *ᵥ v ≠ 0 := by
    have eq := (F_single L (v := v) j a).trans (ite_eq_right ha)
    intro hz
    have t := (bij L h hv hne hc col).1
      (eq.trans (hz.trans (mulVec_zero _).symm))
    simpa using congrFun t a
  obtain ⟨c,hc⟩ : ∃ c : ℂ, L (e j a) *ᵥ L (e a j) *ᵥ v = c • v := by
    have h := lie_apply (L (e j a)) (L (e a j)) v
    obtain ⟨s,hs⟩ := eigen_e L hv j
    obtain ⟨t,ht⟩ := eigen_e L hv a
    rw [col ha.symm ha, mulVec_zero, sub_zero, ← L.map_lie, lie_e_flip, hdiag,
      map_sub, sub_mulVec, hs, ht, ← sub_smul] at h
    exact ⟨_,h.symm⟩
  have dbl : ⁅L (e a j), ⁅L (e j a), L (e a j)⁆⁆ *ᵥ v =
      (2 : ℂ) • (L (e a j) *ᵥ v) := by
    rw [← L.map_lie, ← L.map_lie, lie_twice_e ha,
      show e j a j a = 1 by simp [e], mul_one, map_smul, smul_mulVec]
  rw [lie_apply, lie_apply, lie_apply, twice L h hv hne ha ha,
    col ha.symm ha, mulVec_zero, mulVec_zero, sub_zero, zero_sub, sub_neg_eq_add,
    hc, mulVec_smul, ← add_smul] at dbl
  have e := smul_left_injective ℂ hm dbl
  have : c = 1 := by
    apply mul_left_cancel₀ (two_ne_zero' ℂ)
    rwa [mul_one, two_mul]
  rw [hc, this, one_smul]

lemma inner_col : ∀ X ∈ sl ι, L X * F L v j = F L v j * X := by
  let P := F L v j
  let K : LieSubalgebra ℂ (Mat ι) := {
    carrier := {X | L X * P = P * X}
    zero_mem' := by simp
    add_mem' := fun hx hy => by
      rw [Set.mem_ofPred] at hx hy ⊢
      rw [map_add, Matrix.add_mul, Matrix.mul_add, hx, hy]
    smul_mem' := fun c _ hx => by
      rw [Set.mem_ofPred] at hx ⊢
      rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, hx]
    lie_mem' := fun hx hy => by
      rw [Set.mem_ofPred] at hx hy ⊢
      rw [L.map_lie, Ring.lie_def, Ring.lie_def, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc, Matrix.mul_assoc, hx, hy]
      simp only [← Matrix.mul_assoc, hx, hy]
  }
  have up {a} (ha : a ≠ j) : e a j ∈ K := by
    change L (e a j) * F L v j = F L v j * single a j 1
    apply ext_of_mulVec_single
    intro b
    rw [← mulVec_mulVec, ← mulVec_mulVec, F_single, single_mulVec_eq, mulVec_smul,
      F_single, ite_eq_right ha]
    by_cases hb : b = j
    · simp [hb]
    rw [ite_eq_right hb, twice L h hv hne ha hb]
    simp [Ne.symm hb]
  have dn {a} (ha : a ≠ j) : e j a ∈ K := by
    change L (e j a) * F L v j = F L v j * single j a 1
    apply ext_of_mulVec_single
    intro b
    rw [← mulVec_mulVec, ← mulVec_mulVec, F_single, single_mulVec_eq, mulVec_smul,
      F_single, ite_eq_left rfl]
    by_cases hb : b = j
    · simp [hb, col ha.symm ha, ha]
    rw [ite_eq_right hb]
    by_cases hab : a = b
    · subst b
      rw [flip L h hv hne hc col ha]
      simp
    rw [Pi.single_eq_of_ne hab, mul_zero, zero_smul]
    have r := lie_apply (L (e b j)) (L (e j a)) v
    rw [← L.map_lie, lie_e_e (Ne.symm hab), col (Ne.symm hab) ha, col ha.symm ha,
      mulVec_zero, zero_sub, eq_comm, neg_eq_zero] at r
    exact r
  change sl ι ≤ K
  refine sl_le_lie _ (fun a b hab => ?_)
  by_cases ha : a = j
  · subst a
    exact dn hab.symm
  by_cases hb : b = j
  · subst b
    exact up hab
  rw [← lie_e_e hab j]
  exact K.lie_mem (up ha) (dn hb)

end Column

variable [Nonempty ι] [Nonempty κ]

lemma full_classification (h : Full L) (hc : Fintype.card ι = Fintype.card κ) :
    ∃ f : Matrix κ ι ℂ, Bijective f.mulVec ∧
      ((∀ X ∈ sl ι, L X * f = f * X) ∨
       (∀ X ∈ sl ι, L X * f = f * nt X)) := by
  obtain ⟨v,hne,hv⟩ := weight_exists L
  rcases star L h hv with ⟨j,hj⟩|⟨j,hj⟩
  · have col {a b} (hab : a ≠ b) (hb : b ≠ j) : L (e a b) *ᵥ v = 0 :=
      by_contra fun h => hb (hj _ _ ⟨hab,h⟩)
    exact ⟨_,bij L h hv hne hc col,.inl (inner_col L h hv hne hc col)⟩
  let T := L.comp nt
  have ht : Full T := by
    intro A
    obtain ⟨X,c,rfl⟩ := h A
    refine ⟨nt X,c,?_⟩
    rw [show T (nt X) = L X from congrArg L (nt_nt X)]
  have hw : WeightVec T v := by
    intro p
    obtain ⟨z,hz⟩ := hv p
    refine ⟨-z,?_⟩
    change L (-(diagonal p)ᵀ) *ᵥ v = _
    rw [diagonal_transpose, map_neg, neg_mulVec, hz, neg_smul]
  have col {a b} (hab : a ≠ b) (hb : b ≠ j) : T (e a b) *ᵥ v = 0 := by
    change L (nt _) *ᵥ v = _
    rw [nt_e, map_neg, neg_mulVec, neg_eq_zero]
    by_contra h'
    exact hb (hj _ _ ⟨hab.symm,h'⟩)
  refine ⟨_, bij T ht hw hne hc col, .inr (fun X hX => ?_)⟩
  rw [← inner_col T ht hw hne hc col _ (nt_mem hX),
    show T (nt X) = L X from congrArg L (nt_nt X)]

theorem iso (φ : sl ι ≃ₗ⁅ℂ⁆ sl κ) :
    ∃ f : Matrix κ ι ℂ, Bijective f.mulVec ∧
      ((∀ X : sl ι, (φ X).val * f = f * X.val) ∨
       (∀ X : sl ι, (φ X).val * f = f * nt X.val)) := by
  have hc : Fintype.card ι = Fintype.card κ := by
    have e := dim_sl ι
    rw [φ.toLinearEquiv.finrank_eq, dim_sl] at e
    exact (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp e.symm
  let T := (sl κ).incl.comp (φ.toLieHom.comp slim)
  have t (X : sl ι) : T X.val = (φ X).val := by
    change (φ (slim _)).val = _
    rw [slim_id]
  have h : Full T := by
    intro A
    obtain ⟨X,hX⟩ := φ.surjective (slim A)
    refine ⟨X.val,A.trace / Fintype.card κ,?_⟩
    change φ X = _ at hX
    rw [t, hX, slim_val, sub_add_cancel]
  obtain ⟨f,hf,he⟩ := full_classification T h hc
  simp_rw [← t]
  exact ⟨f,hf,he.imp (fun h X => h _ X.property) (fun h X => h _ X.property)⟩

end Classification


section Consequence

variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable [Nonempty ι]

lemma proportional {A B : Matrix κ ι ℂ}
    (ha : Bijective A.mulVec) (hb : Bijective B.mulVec)
    (h : ∀ X ∈ sl ι, ∃ Y : Mat κ, A * X = Y * A ∧ B * X = Y * B) :
    ∃ c : ℂ, c ≠ 0 ∧ A = c • B := by
  obtain ⟨V,hv⟩ := mulVec_surjective_iff_exists_right_inverse.mp hb.surjective
  have bv : B * (V * A) = A := by rw [← Matrix.mul_assoc, hv, Matrix.one_mul]
  have comm (X) (hx : X ∈ sl ι) : Commute X (V * A) := by
    obtain ⟨Y,eya,eyb⟩ := h X hx
    apply mat_cancel_left hb.injective
    rw [← Matrix.mul_assoc, eyb, Matrix.mul_assoc, bv, ← eya,
      ← Matrix.mul_assoc B _ X, bv]
  obtain ⟨c,hc⟩ := mem_range_scalar_of_commute_single (fun _ _ hn => comm _ (e_mem hn))
  have sc : scalar ι c = c • (1 : Mat ι) := by
    ext a b
    simp [scalar_apply, diagonal_apply, one_apply]
  have e' : A = c • B := by
    rw [← bv, ← hc, sc, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨_,fun hz => ?_,e'⟩
  rw [hz, zero_smul] at e'
  exact one_ne_zero (ha.injective (show A *ᵥ 1 = A *ᵥ 0 from by simp [e']))

lemma graph_consequence [Nonempty κ] {S : Type}
    (R : S → GL ι ℂ) (T : S → GL κ ℂ) (φ : sl ι ≃ₗ⁅ℂ⁆ sl κ)
    (h : ∀ g (X : sl ι), ∃ X' : sl ι,
      (R g).val * X.val = X'.val * (R g).val ∧
      (T g).val * (φ X).val = (φ X').val * (T g).val) :
    ∃ f : Matrix κ ι ℂ, Bijective f.mulVec ∧
      ((∀ g, ∃ c : ℂ, c ≠ 0 ∧ f * (R g).val = c • ((T g).val * f)) ∨
       (∀ g, ∃ c : ℂ, c ≠ 0 ∧ f * (glDual (R g)).val = c • ((T g).val * f))) := by
  obtain ⟨f,hf,hd|hd⟩ := Classification.iso φ
  · refine ⟨f,hf,.inl fun g =>
      proportional (mbij_mul hf (mbij_gl _)) (mbij_mul (mbij_gl _) hf) ?_⟩
    intro X hX
    obtain ⟨X',hr,ht⟩ := h g ⟨X,hX⟩
    exact ⟨_, msq_comp (hd X').symm hr, msq_comp ht (hd ⟨_,hX⟩).symm⟩
  · refine ⟨f,hf,.inr fun g =>
      proportional (mbij_mul hf (mbij_gl _)) (mbij_mul (mbij_gl _) hf) ?_⟩
    intro X hX
    obtain ⟨X',hr,ht⟩ := h g ⟨_,nt_mem hX⟩
    have e : (glDual (R g)).val * nt (nt X) = nt X'.val * (glDual (R g)).val := by
      rw [nt_apply, nt_apply X'.val, Matrix.mul_neg, Matrix.neg_mul]
      exact congrArg Neg.neg (msq_dual hr.symm).symm
    rw [← nt_nt X]
    exact ⟨_, msq_comp (hd X').symm e, msq_comp ht (hd ⟨_,nt_mem hX⟩).symm⟩

end Consequence

end OAI.NumberTheory.Transcendence.MumfordTate.HigherPeriods
