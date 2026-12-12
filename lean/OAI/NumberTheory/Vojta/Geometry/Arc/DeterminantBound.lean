module

public import OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.PSeries

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
open MvPolynomial

variable {F V : Type} [Field F]
variable {O : V → ValuationSubring F} {h : V → F}
variable {N r D : ℕ} {diag : V → Fin r → F}
namespace Test
variable (T : Test O h N r D diag)

/-! ## Multilinear completion -/

open Function in
lemma completion {E I : Type} [AddCommGroup E] [Module F E]
    (H : Submodule F E) (ok : V → E → Prop)
    (vec : ∀ U : Submodule F E, ¬ H ≤ U →
      ∃ p ∈ H, p ∉ U ∧ ∀ v, ∃ q ∈ H, q-p ∈ U ∧ ok v q)
    (f : MultilinearMap F (fun _ : I => E) F)
    (s : Finset I) (x : I → E) (hx : ∀ i, x i ∈ H) (nx : f x ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∀ v, ∃ y : I → E, f y = c ∧ (∀ i, y i ∈ H) ∧
      (∀ i ∉ s, y i = x i) ∧ ∀ i ∈ s, ok v (y i) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨_, nx, fun _ => ⟨_, rfl, hx, fun _ _ => rfl, by simp⟩⟩
  | @insert i s hi ih =>
    let U := ⨅ y : I → E, ⨅ (_ : ∀ j, y j ∈ H) (_ : ∀ j ∉ insert i s, y j = x j),
      LinearMap.ker (f.toLinearMap y i)
    have mem (z : E) : z ∈ U ↔ ∀ y : I → E, (∀ j, y j ∈ H) →
        (∀ j ∉ insert i s, y j = x j) → f.toLinearMap y i z = 0 := by
      simp only [U, Submodule.mem_iInf, LinearMap.mem_ker]
    have ne : ¬ H ≤ U := fun le => nx (by
      simpa using (mem (x i)).mp (le (hx i)) x hx (fun _ _ => rfl))
    obtain ⟨p, hp, np, lp⟩ := vec U ne
    rw [mem] at np
    push Not at np
    obtain ⟨y, hy, ey, ny⟩ := np
    obtain ⟨c, nc, L⟩ := ih (update y i p) (by
      intro j
      rw [update_apply]
      split
      · exact hp
      · apply hy) ny
    refine ⟨c, nc, fun v => ?_⟩
    obtain ⟨z, fz, hz, ez, lz⟩ := L v
    obtain ⟨q, hq, dq, lq⟩ := lp v
    have zi : z i = p := by simpa using ez i hi
    have zx : ∀ j ∉ insert i s, z j = x j := by
      intro j hj
      obtain ⟨ji, js⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
      rw [ez j js, update_of_ne ji, ey j hj]
    refine ⟨update z i q, ?_, ?_, ?_, ?_⟩
    · have eq := (mem _).mp dq z hz zx
      rw [← zi, map_sub, sub_eq_zero] at eq
      exact eq.trans (by simp [fz])
    · intro j
      rw [update_apply]
      split
      · exact hq
      · apply hz
    · intro j hj; rw [update_of_ne (not_or.mp (mt Finset.mem_insert.mpr hj)).1, zx j hj]
    · intro j hj
      rw [update_apply]
      split
      · exact lq
      · apply lz
        exact (Finset.mem_insert.mp hj).resolve_left (by assumption)

/-! ## Triangular determinant under substitution -/

local notation "A" => Fin N × Fin r
local notation "Exp" => (A) →₀ ℕ
local notation "R" => Poly N r F

lemma split {d : Exp} (hd : d ≠ 0) :
    ∃ (a : A) (e : Exp), d = Finsupp.single a 1 + e := by
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp hd
  exact ⟨a, exists_add_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero ha))⟩

-- Use a second weight; variable images can only move strictly upwards (away
-- from the diagonal).
def pot : Exp →+ ℕ := Finsupp.weight fun a : A => r + a.2.val
lemma pot_single (a : A) : pot (Finsupp.single a 1) = r + a.2.val := by
  rw [pot, Finsupp.weight_single, one_smul]

structure Tri (p : R) (d : Exp) (x : F) : Prop where
  lead : p.coeff d = x
  up (i : Exp) (h : p.coeff i ≠ 0) : i = d ∨ pot d < pot i

lemma Tri.mul {p q : R} {d e : Exp} {x y : F}
    (hp : Tri p d x) (hq : Tri q e y) : Tri (p*q) (d+e) (x*y) := by
  have unique (i j : Exp) (low : pot (i+j) ≤ pot (d+e))
      (nz : p.coeff i * q.coeff j ≠ 0) : i = d ∧ j = e := by
    rw [map_add, map_add] at low
    rcases hp.up i (left_ne_zero_of_mul nz) with rfl|h <;>
      rcases hq.up j (right_ne_zero_of_mul nz) with rfl|h' <;> first | exact ⟨rfl, rfl⟩ | omega
  constructor
  · rw [coeff_mul, Finset.sum_eq_single (d, e), hp.lead, hq.lead]
    · rintro ⟨i, j⟩ hij ne
      have sum : i+j = d+e := Finset.mem_antidiagonal.mp hij
      by_contra nz
      obtain ⟨rfl, rfl⟩ := unique i j (by rw [sum]) nz
      exact ne rfl
    · simp
  · intro k nz
    refine or_iff_not_imp_right.mpr fun low => ?_
    rw [coeff_mul] at nz
    obtain ⟨⟨i, j⟩, hij, nz'⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    have sum : i+j = k := Finset.mem_antidiagonal.mp hij
    subst k
    obtain ⟨rfl, rfl⟩ := unique i j (le_of_not_gt low) nz'
    rfl

variable (v : V)

lemma tri_images (a : A) :
    Tri (T.images v a) (Finsupp.single a 1) (diag v a.2) := by
  refine ⟨T.images_diag v a.1 a.2, fun i nz => ?_⟩
  have wt_i := T.images_hom v a nz
  obtain ⟨⟨ℓ, j⟩, e, rfl⟩ := split (d := i) (by rintro rfl; simp [wt] at wt_i)
  rw [pot_single, map_add, pot_single]
  by_cases ze : e = 0
  · subst e
    simp only [add_zero] at nz wt_i
    obtain ⟨k, l⟩ := a
    have eq : ℓ = k := by simpa [Finsupp.weight_single, wt, Fin.val_inj] using wt_i
    subst k
    rcases lt_trichotomy j l with h | rfl | h
    · exact False.elim (nz (T.images_tri _ _ _ _ h))
    · left; simp
    · right; simpa using Fin.lt_def.mp h
  obtain ⟨b, f, rfl⟩ := split ze
  right
  rw [map_add, pot_single]
  omega

lemma tri_mono (d : Exp) :
    Tri (aeval (T.images v) (monomial d (1 : F))) d (∏ a : A, diag v a.2 ^ d a) := by
  induction d using WellFounded.induction (measure (pot (N := N) (r := r))).wf with
  | h d ih =>
    by_cases zd : d = 0
    · subst d
      simp only [monomial_zero', map_one, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
        Finset.prod_const_one]
      refine ⟨by simp, fun i nz => Or.inl ?_⟩
      simpa [coeff_one, eq_comm] using nz
    obtain ⟨a, e, rfl⟩ := split zd
    have low : pot e < pot (Finsupp.single a 1 + e) := by
      rw [map_add, pot_single]
      omega
    rw [show monomial (Finsupp.single a 1 + e) (1 : F) = X a * monomial e 1 by
      simp [X], map_mul, aeval_X]
    simp_rw [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single a, Finsupp.single_eq_same, pow_one]
    · exact (T.tri_images v a).mul (ih e low)
    · intro b _ ne
      rw [Finsupp.single_eq_of_ne ne, pow_zero]
    · simp

abbrev Mons (N r n : ℕ) := {d : Fin N × Fin r →₀ ℕ // Finsupp.weight wt d = n}
variable {n : ℕ}
local notation "M" => Mons N r n

noncomputable instance : Fintype M :=
  (Finsupp.finite_of_nat_weight_eq wt (fun _ => Nat.succ_ne_zero _) n).fintype

-- Row conventions.
def mat (n : ℕ) : Matrix (Mons N r n) (Mons N r n) F :=
  Matrix.of fun i j => (aeval (T.images v) (monomial i.1 (1 : F))).coeff j.1

lemma det_tri {I : Type} [Fintype I] [DecidableEq I] (g : Matrix I I F)
    (f : I → ℕ) (hg : ∀ i j, g i j ≠ 0 → j = i ∨ f i < f j) :
    g.det = ∏ i, g i i := by
  let e := Fintype.equivFin I
  let := LinearOrder.lift' (fun i => toLex (f i, e i))
    (fun _ _ h => e.injective (congrArg (fun x => (ofLex x).2) h))
  refine Matrix.det_of_isUpperTriangular fun i j h => ?_
  by_contra nz
  exact h.not_gt (show i < j from Prod.Lex.left _ _ ((hg i j nz).resolve_left h.ne))

lemma det_mat :
    (T.mat v n).det = ∏ a : A, diag v a.2 ^ (∑ d : M, d.1 a) := by
  rw [det_tri _ (fun i => pot i.1)]
  · have lead (i : M) :
        T.mat v n i i = ∏ a : A, diag v a.2 ^ i.1 a := (T.tri_mono v i.1).lead
    simp_rw [lead, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_comm
  · exact fun i j => (Or.imp_left Subtype.ext) ∘ (T.tri_mono v i.1).up j.1

lemma mat_image (p : R) (hp : IsWeightedHomogeneous wt p n) (j : M) :
    (∑ i : M, p.coeff i.1 * T.mat v n i j) =
    (aeval (T.images v) p).coeff j.1 := by
  have expand : (∑ i : M, p.coeff i.1 • monomial i.1 (1 : F)) = p := by
    induction hp using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add p q _ _ hp hq => simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib, hp, hq]
    | monomial d x hr =>
      let i : M := ⟨d, hr⟩
      simp [show d = i.1 from rfl, coeff_monomial, Subtype.val_inj,
        apply_ite (monomial _), ← map_smul]
  conv_rhs =>
    rw [← expand, map_sum, coeff_sum]
  simp_rw [map_smul, coeff_smul]
  rfl

def coeffsMat (x : M → R) : Matrix M M F := Matrix.of fun i j => (x i).coeff j.1

include T in
lemma det_bound [Nonempty V] (B : Budget O h) (hN : 0 < N) :
    ∃ b, ∀ n e, (D+1)*n + b ≤ N*e →
    ∃ c : F, c ≠ 0 ∧ ∀ v,
      h v ^ (e * Fintype.card (Mons N r n)) *
        (c * ∏ a : A, diag v a.2 ^ (∑ d : Mons N r n, d.1 a)) ∈ O v := by
  obtain ⟨b, hb⟩ := T.vector B hN
  refine ⟨b, fun n e le => ?_⟩
  let I := Mons N r n
  let f : MultilinearMap F (fun _ : I => R) F :=
    Matrix.detRowAlternating.toMultilinearMap.compLinearMap
      (fun _ => LinearMap.pi fun i : I => lcoeff F i.1)
  let x (i : I) : R := monomial i.1 1
  have nx : f x ≠ 0 := by
    change (coeffsMat x).det ≠ 0
    have eq : coeffsMat x = 1 := by
      ext i j
      simp [coeffsMat, x, coeff_monomial, Matrix.one_apply, Subtype.val_inj]
    rw [eq, Matrix.det_one]; exact one_ne_zero
  obtain ⟨c, nc, L⟩ := completion _ (fun v q => C (h v ^ e) * q ∈ T.lattice v)
    (hb n e le) f Finset.univ x (fun i => isWeightedHomogeneous_monomial _ _ _ i.2) nx
  refine ⟨c, nc, fun v => ?_⟩
  obtain ⟨y, dy, hy, -, ly⟩ := L v
  change (coeffsMat y).det = c at dy
  rw [pow_mul, ← dy, ← T.det_mat v, ← Matrix.det_mul, ← Matrix.det_smul, Matrix.det_apply']
  refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp only [coeffsMat, Matrix.of_apply]
  rw [T.mat_image v _ (hy (σ j))]
  have z := T.mem_lattice.mp (ly (σ j) (Finset.mem_univ _)) j.1
  rwa [map_mul, aeval_C, algebraMap_eq, coeff_C_mul] at z

/-! ## Exponent count -/

/-- Sum of exponents in weight-n monomials, for any variable of given weight. -/
def count (N r n k : ℕ) : ℕ :=
  Nat.card { z : ℕ × (Fin N × Fin r →₀ ℕ) //
      (z.1 + 1) * k + Finsupp.weight wt z.2 = n }

lemma sum_exps_div (a : A) (q : ℕ) (hq : 0 < q) :
    (∑ d : M, d.1 a / q) = count N r n (q * wt a) := by
  let X' := { z : ℕ × (Exp) // (z.1 + 1) * (q*wt a) + Finsupp.weight wt z.2 = n }
  let f : X' → Σ d : M, Fin (d.1 a / q) := fun z =>
    ⟨⟨Finsupp.single a ((z.1.1 + 1)*q) + z.1.2, by
        rw [map_add, Finsupp.weight_single, smul_eq_mul, mul_assoc]
        exact z.2⟩, ⟨z.1.1, by
        apply Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hq).mpr _)
        simp⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨i, d⟩, hd⟩ ⟨⟨j, e⟩, he⟩ h
      have eq : i = j := congrArg (fun z => z.2.val) h
      subst j
      have de : d = e := add_left_cancel (congrArg (fun z => z.1.val) h)
      subst e; rfl
    · rintro ⟨⟨d, hd⟩, i, hi⟩
      change i+1 ≤ d a / q at hi
      obtain ⟨e, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr
        ((Nat.le_div_iff_mul_le hq).mp hi))
      rw [map_add, Finsupp.weight_single, smul_eq_mul, mul_assoc] at hd
      exact ⟨⟨⟨i, e⟩, hd⟩, rfl⟩
  change _ = Nat.card X'
  rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

lemma sum_exps (a : A) : (∑ d : M, d.1 a) = count N r n (wt a) := by
  simpa using sum_exps_div (n := n) a 1 one_pos

open Filter in
lemma floor_gain (k : ℕ) :
    ∃ N > 0, ∀ x : ℕ, k*x ≤ (∑ i : Fin N, x / (i.val+1)) + N := by
  obtain ⟨N, hN, g⟩ := ((eventually_gt_atTop 0).and
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_ge_atTop (k : ℝ)))).exists
  rw [← Fin.sum_univ_eq_sum_range] at g
  refine ⟨N, hN, fun x => ?_⟩
  have le : (k : ℝ)*x ≤ ∑ i : Fin N, ((x / (i.val+1) : ℕ) + (1 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg x)).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < i.val+1)]
    exact_mod_cast (Nat.lt_mul_div_succ x (Nat.succ_pos i.val)).le
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at le
  exact_mod_cast le

lemma total_bound (a : A) (ha : wt a = 1) :
    Fintype.card M * n ≤ N * r * (∑ d : M, d.1 a) := by
  calc
    _ = ∑ d : M, ∑ b : A, d.1 b * wt b := by
      symm
      have weight (d : M) : (∑ b : A, d.1 b * wt b) = n := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using d.property
      simp [weight]
    _ ≤ ∑ _b : A, (∑ d : M, d.1 a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      have de := sum_exps_div (n := n) a (wt b) (Nat.succ_pos _)
      rw [ha, mul_one] at de
      rw [← Finset.sum_mul, sum_exps, ← de, Finset.sum_mul]
      exact Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
    _ = _ := by simp

def gain (N r n : ℕ) : ℕ := ∑ i : Fin N, count N r n (i.val+1)

lemma gain_large (r k : ℕ) (hr : 0 < r) :
    ∃ N > 0, ∀ p > N, k*p*Fintype.card (Mons N r (N*p)) < gain N r (N*p) := by
  obtain ⟨N, hN, g⟩ := floor_gain ((k+1)*r)
  refine ⟨N, hN, fun p hp => ?_⟩
  let a : Fin N × Fin r := (⟨0, hN⟩, ⟨0, hr⟩)
  let I := Mons N r (N*p)
  have card : 0 < Fintype.card I := Fintype.card_pos_iff.mpr
    ⟨⟨Finsupp.single a (N*p), by rw [Finsupp.weight_single, show wt a = 1 from rfl,
      smul_eq_mul, mul_one]⟩⟩
  apply lt_of_add_lt_add_right (a := Fintype.card I * N)
  calc
    _ < k*p*Fintype.card I + Fintype.card I * p :=
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hp card) _
    _ = (k+1) * (Fintype.card I * p) := by ring
    _ ≤ (k+1) * (r * ∑ d : I, d.1 a) := by
      apply Nat.mul_le_mul_left
      apply Nat.le_of_mul_le_mul_left _ hN
      rw [mul_left_comm N, ← mul_assoc N r]
      exact total_bound a rfl
    _ ≤ ∑ d : I, ((∑ i : Fin N, d.1 a / (i.val+1)) + N) := by
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_le_sum (fun d _ => g _)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Finset.sum_comm]
      simp_rw [I, sum_exps_div a _ (Nat.succ_pos _), show wt a = 1 from rfl, mul_one]
      rfl

end Test
open Test

public theorem cheapDeterminant : FiltrationDeterminantBound := by
  intro F V _ O h B r D diag tests k
  cases isEmpty_or_nonempty V
  · exact ⟨1, one_pos, 1, one_ne_zero, fun v => isEmptyElim v⟩
  rcases r.eq_zero_or_pos with rfl | hr
  · exact ⟨1, one_pos, 1, one_ne_zero, fun v => by simpa using B.integral v⟩
  obtain ⟨N, hN, g⟩ := gain_large r (k*(D+2)) hr
  obtain ⟨T⟩ := tests N hN
  obtain ⟨b, hb⟩ := T.det_bound B hN
  let p := b + N + 1
  let n := N * p
  let e := (D+2)*p
  have le : (D+1)*n + b ≤ N*e := calc
    _ ≤ (D+1)*n + n := by
      have bp : b ≤ p := by omega
      exact Nat.add_le_add_left (bp.trans (Nat.le_mul_of_pos_left p hN)) _
    _ = _ := by unfold n e; ring
  let w := e * Fintype.card (Mons N r n)
  let m := gain N r n
  have wm : w * k < m := by
    have : w*k = k*(D+2)*p*Fintype.card (Mons N r n) := by unfold w e; ring
    exact this.trans_lt (g p (by omega))
  obtain ⟨c, nc, L⟩ := hb n e le
  refine ⟨m, Nat.zero_le _ |>.trans_lt wm, c^k, pow_ne_zero _ nc, fun v => ?_⟩
  let z := ∏ i, diag v i
  specialize L v
  simp_rw [sum_exps, Fintype.prod_prod_type_right] at L
  have local_bound : h v ^ w * (c * z ^ m) ∈ O v := by
    simp only [wt, Finset.prod_pow_eq_pow_sum, Finset.prod_pow] at L
    exact L
  have bound := mul_mem (pow_mem (B.integral v) (m-w*k)) (pow_mem local_bound k)
  rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add, Nat.sub_add_cancel wm.le,
    mul_pow, ← pow_mul, mul_comm m k, pow_mul, mul_comm (c^k), ← mul_assoc, ← mul_pow] at bound
  exact bound

end OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
