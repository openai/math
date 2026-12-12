module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PmtSystem
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.SplitStatement

/-!
# Modification step

Given integral periods Y, construct a modification of the trivial
bundle having lattice Y at the de Rham point. We do this concretely:
the inclusion into the trivial bundle over one fundamental annulus
is a matrix J over A with determinant a power of t. Split the bundle
on a cycle. We obtain a matrix B over C, columns homogeneous, a
scaled inverse, and base-change identities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Pmt

open Arith.Local Deep

variable {n : Type} [Fintype n] [DecidableEq n]

namespace Modification

section Row

variable {A D k : Type} [CommRing A] [CommRing D] [Field k]

/-- Extract a single length-one modification. -/
lemma extract (f : A →+* D) (θ : D →+* k) (t : A)
    (tr : Trait (f t) θ) (sur : Function.Surjective (fun x => θ (f x)))
    (Y : Matrix n n D) (hy : θ Y.det = 0) :
    ∃ (S : Matrix n n A) (Y' : Matrix n n D), S.det = t ∧ S.map f * Y' = Y := by
  rw [mm_det] at hy
  obtain ⟨c,hc,he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hy
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  choose x hx using fun j => sur (-(c i)⁻¹ * c j)
  let s := Finset.univ.erase i
  have hd (l) : f t ∣ Y i l - ∑ j ∈ s, f (x j) * Y j l := by
    rw [← tr.ker, map_sub, map_sum]
    simp_rw [map_mul, hx, mul_assoc, ← Finset.mul_sum, neg_mul]
    apply mul_left_cancel₀ hi
    rw [sub_neg_eq_add, mul_add, mul_inv_cancel_left₀ hi, mul_zero,
      Finset.add_sum_erase _ (fun j => c j * θ (Y j l)) (Finset.mem_univ i)]
    exact congrFun he l
  choose y hy using hd
  let r := Function.update x i t
  refine ⟨Matrix.updateRow 1 i r, Y.updateRow i y, ?_, ?_⟩
  · rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
    exact Function.update_self ..
  · rw [Matrix.map_updateRow, mm_one, Matrix.updateRow_mul, one_mul]
    ext i' l
    by_cases e : i' = i
    · subst i'
      rw [Matrix.updateRow_self]
      change ∑ j, f (r j) * Y.updateRow i y j l = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Matrix.updateRow_self,
        show r i = t by simp [r]]
      suffices ∑ j ∈ s, f (r j) * Y.updateRow i y j l = ∑ j ∈ s, f (x j) * Y j l by
        rw [this]
        exact (sub_eq_iff_eq_add.mp (hy l)).symm
      refine Finset.sum_congr rfl fun j hj => ?_
      have h := (Finset.mem_erase.mp hj).1
      rw [Matrix.updateRow_ne h, show r j = x j by simp [r, h]]
    · rw [Matrix.updateRow_ne e, Matrix.updateRow_ne e]

lemma lift_matrix (f : A →+* D) (θ : D →+* k) (t : A)
    (tr : Trait (f t) θ) (sur : Function.Surjective (fun x => θ (f x)))
    (Y : Matrix n n D) (hy : Y.det ≠ 0) :
    ∃ (J : Matrix n n A) (N : ℕ) (P : Matrix n n D),
      J.det = t ^ N ∧ IsUnit P ∧ J.map f * P = Y := by
  obtain ⟨m,u,h⟩ := tr.factor hy
  clear hy
  induction m generalizing Y with
  | zero =>
    rw [pow_zero, one_mul] at h
    refine ⟨1, 0, Y, by simp, ?_, by rw [mm_one, one_mul]⟩
    rw [Matrix.isUnit_iff_isUnit_det, h]
    exact u.isUnit
  | succ m ih =>
    rw [pow_succ', mul_assoc] at h
    obtain ⟨S,Y',hS,hY⟩ := extract f θ t tr sur Y ((tr.ker _).mpr ⟨_,h⟩)
    rw [← hY, Matrix.det_mul, ← mm_det, hS] at h
    have := tr.domain
    obtain ⟨J,N,P,hJ,hP,e⟩ := ih Y' (mul_left_cancel₀ tr.prime.ne_zero h)
    exact ⟨S * J, N+1, P, by rw [Matrix.det_mul, hS, hJ, pow_succ'], hP,
      by rw [Matrix.map_mul, mul_assoc, e, hY]⟩

end Row

variable {p : ℕ} [Fact p.Prime] (M : Model p)

/-- Split the modification, writing the conclusion in terms of the
matrix of the inclusion on patches. -/
lemma split_J (split : Splitting) (J : Matrix n n M.A) (N : ℕ) (hJ : J.det = M.t ^ N) :
    ∃ h : ℕ, 0 < h ∧ ∃ (w : n → ℤ) (X : ZMod h → (Matrix n n M.A)ˣ), ∀ i,
      (J * (X i).val).map M.hi =
        (J * (X (i+1)).val).map M.lo *
          Matrix.diagonal (fun j => (p : M.L) ^ (if i+1=0 then -w j else 0)) := by
  have jne : J.det ≠ 0 := hJ ▸ pow_ne_zero _ M.t_ne
  have ok (f : M.A →ₐ[ℚ_[p]] M.L) (hf : Function.Injective f) : IsUnit (J.map f) := by
    rwa [Matrix.isUnit_iff_isUnit_det, ← mm_det, isUnit_iff_ne_zero,
      map_ne_zero_iff _ hf]
  have hl := ok M.lo M.lo_injective
  let D := hl.unit⁻¹ * (ok M.hi M.hi_injective).unit
  have hd : J.map M.lo * D.val = J.map M.hi := hl.unit.mul_inv_cancel_left _
  have fne : J.adjugate.det ≠ 0 := by
    rw [Matrix.det_adjugate]
    exact pow_ne_zero _ jne
  have rel : D.val * J.adjugate.map M.hi = ((p : M.L)^(N : ℤ)) • J.adjugate.map M.lo := by
    apply hl.mul_left_cancel
    rw [← mul_assoc, hd, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul,
      Matrix.mul_adjugate, hJ, mm_smul, mm_smul, mm_one, mm_one, smul_smul,
      map_pow, map_pow, M.hi_t, mul_pow, zpow_natCast]
  obtain ⟨h,hh,w,X,hx⟩ := split M D J.adjugate N fne rel
  exact ⟨h,hh,w,X, fun i => by rw [Matrix.map_mul, ← hd, mul_assoc, hx, Matrix.map_mul,
    mul_assoc]⟩

variable {h : ℕ}

omit [Fintype n] [DecidableEq n] in
lemma patch_ext {B B' : Matrix n n (M.C h)}
    (hyp : ∀ i, B.map (patch M i) = B'.map (patch M i)) : B = B' :=
  Matrix.ext fun j k => funext fun i => congr($(hyp i) j k)

/-- Matrix of homogeneous columns with a scaled inverse over the cycle. -/
structure Pair (w : n → ℤ) (B V : Matrix n n (M.C h)) (N : ℕ) : Prop where
  bal : Balanced 0 w B
  right : B * V = (M.tCycle h ^ N) • (1 : Matrix n n (M.C h))
  left : V * B = (M.tCycle h ^ N) • (1 : Matrix n n (M.C h))

lemma modify (split : Splitting) (Y : Matrix n n (BDPlus p)) (hy : Y.det ≠ 0) :
    ∃ h : ℕ, 0 < h ∧
    ∃ (w : n → ℤ) (B V : Matrix n n (M.C h)) (N : ℕ), Pair M w B V N ∧
      ∀ i, ∃ P : Matrix n n (BDPlus p), IsUnit P ∧ B.map (ev M i) * P = Y := by
  have par : BD.Parameter (M.eval M.t) := M.eval_t.symm ▸ BD.t_parameter (eps p)
  obtain ⟨J,N,Q,hJ,hQ,he⟩ :=
    lift_matrix M.eval.toRingHom _ M.t par M.surjective_res Y hy
  obtain ⟨h,hh,w,X,hX⟩ := split_J M split J N hJ
  let B : Matrix n n (M.C h) := .of fun j k i => (J * (X i).val) j k
  let scale (i : ZMod h) := ((p : M.A)^i.val)^N
  let v (i : ZMod h) := scale i • ((X i)⁻¹.val * J.adjugate)
  let V : Matrix n n (M.C h) := .of fun j k i => v i j k
  have hb i : B.map (patch M i) = J * (X i).val := rfl
  have hv i : V.map (patch M i) = scale i • ((X i)⁻¹.val * J.adjugate) := rfl
  have hs i : scale i * M.t ^ N = patch M i (M.tCycle h ^ N) := (mul_pow _ _ _).symm
  refine ⟨h,hh,w,B,V,N,⟨?_,?_,?_⟩,?_⟩
  · intro j k i
    rw [Pi.zero_apply, zero_sub, mul_comm]
    have hx := congr($(hX i) j k)
    rw [Matrix.mul_diagonal] at hx
    exact hx
  · refine patch_ext M fun i => ?_
    rw [Matrix.map_mul, hb, hv, mm_smul, mm_one, Matrix.mul_smul, mul_assoc,
      Units.mul_inv_cancel_left, Matrix.mul_adjugate, hJ, smul_smul, hs]
  · refine patch_ext M fun i => ?_
    rw [Matrix.map_mul, hv, hb, mm_smul, mm_one, Matrix.smul_mul, mul_assoc,
      ← mul_assoc J.adjugate, Matrix.adjugate_mul, Matrix.smul_mul, one_mul,
      Matrix.mul_smul, Units.inv_mul, hJ, smul_smul, hs]
  · intro i
    refine ⟨(X i)⁻¹.val.map M.eval * Q, (mm_unit _ (X i)⁻¹.isUnit).mul hQ, ?_⟩
    rw [show B.map (ev M i) = (J * (X i).val).map M.eval from rfl,
      ← mul_assoc, ← Matrix.map_mul, mul_assoc, Units.mul_inv, mul_one]
    exact he

/- Endpoint calculation for cancelling an inclusion. -/

def high (i : ZMod h) := M.hi.comp (patch M i)
def low (i : ZMod h) := M.lo.comp (patch M (i+1))

def scale (i : ZMod h) (a : ℤ) := (p : M.L) ^ (if i+1=0 then a else 0)

def twist (i : ZMod h) (w : n → ℤ) := Matrix.diagonal (fun j => scale M i (w j))

lemma gap_iff (i : ZMod h) (a b : ℤ) (x : M.C h) :
    high M i x = scale M i (a-b) * low M i x ↔
    high M i x * scale M i b = scale M i a * low M i x := by
  have hp : (p : M.L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold scale
  split
  · rw [zpow_sub₀ hp, div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ hp)]
  · rw [zpow_zero, mul_one]

variable {v w : n → ℤ}

lemma balanced_iff (X : Matrix n n (M.C h)) :
    Balanced w v X ↔ ∀ i,
      X.map (high M i) * twist M i v = twist M i w * X.map (low M i) := by
  unfold twist
  constructor
  · intro hx i
    ext j k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Matrix.map_apply,
      ← gap_iff]
    exact hx j k i
  · intro hx j k i
    have e := congr($(hx i) j k)
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Matrix.map_apply,
      ← gap_iff] at e
    exact e

lemma tCycle_ne (i : ZMod h) : M.tCycle h i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) M.t_ne

variable {M} {B V : Matrix n n (M.C h)} {N : ℕ}

lemma Pair.high_unit (hb : Pair M w B V N) (i) : IsUnit (B.map (high M i)) := by
  have hn : high M i (M.tCycle h ^ N) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ ((map_ne_zero_iff _ M.hi_injective).mpr (tCycle_ne M i))
  refine IsUnit.of_mul_eq_one ((high M i (M.tCycle h ^ N))⁻¹ • V.map (high M i)) ?_
  rw [Matrix.mul_smul, ← Matrix.map_mul, hb.right, mm_smul, mm_one, smul_smul,
    inv_mul_cancel₀ hn, one_smul]

lemma Pair.cancel (hb : Pair M w B V N) {X} (hx : Balanced 0 v (B * X)) : Balanced w v X := by
  refine (balanced_iff M _).mpr fun i => (hb.high_unit i).mul_left_cancel ?_
  rw [← mul_assoc, ← Matrix.map_mul, (balanced_iff M _).mp hx,
    Matrix.map_mul, ← mul_assoc, ← (balanced_iff M _).mp hb.bal, mul_assoc]

lemma t_pow_BS (N : ℕ) : BD.t (eps p)^N ∈ BS p ∧ (BD.t (eps p)^N)⁻¹ ∈ BS p := by
  have le : BC p ≤ BS p := le_sup_left
  rw [← inv_pow]
  exact ⟨le (pow_mem (BC.t_mem _) _), le (pow_mem (BC.t_inv_mem _) _)⟩

variable [NeZero h]

lemma Pair.good (hb : Pair M w B V N) : Good (BS p) (B.map (evB M 0)) := by
  have ht (m : ℕ) : M.Homogeneous (m * (h : ℤ)) (M.tCycle h ^ m) := by
    induction m with
    | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact .one
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
      exact ih.mul (M.tCycle_homogeneous h)
  have hv : Balanced w (fun _ => -(N * (h : ℤ))) V := by
    apply hb.cancel
    rw [hb.right]
    intro i j
    rw [Pi.zero_apply, sub_neg_eq_add, zero_add, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split
    · rw [mul_one]; exact ht N
    · rw [mul_zero]; exact .zero
  have eval : evB M 0 (M.tCycle h) = BD.t (eps p) := by
    change M.toBD ((p : M.A) ^ (0 : ZMod h).val * M.t) = _
    rw [ZMod.val_zero, pow_zero, one_mul, M.toBD_t]
  refine Good.scaled (hb.bal.semistable 0) (hv.semistable 0) (t_pow_BS N).2
    (inv_mul_cancel₀ (pow_ne_zero _ (BD.t_ne _))) ?_
  rw [← Matrix.map_mul, hb.right, mm_smul, mm_one, map_pow, eval]

end Modification
end OAI.NumberTheory.Transcendence.FF.Pmt
