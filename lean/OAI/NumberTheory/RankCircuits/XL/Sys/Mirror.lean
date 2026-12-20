module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Module

namespace Mirror

open scoped Matrix

variable {G L : Type} [Group G] [Field L]
variable (c h : G) (t : G → L)

def a (g : G) : L := (t g + t (c*g))/2
def d (g : G) : L := (t g - t (c*g))/2
def hi (g : G) : L := a c t (g*h) - a c t g * a c t h
def lo (g : G) : L := d c t (g*h) - d c t g * d c t h
def test : Prop := hi c h t h ≠ 0 ∧ lo c h t h ≠ 0

def frame (g : G) : Matrix (Fin 2) (Fin 2) L :=
  !![a c t g, hi c h t g / hi c h t h; lo c h t g, d c t g]

lemma peg (good : test c h t) : frame c h t h 0 1 = 1 := div_self good.1

lemma trace (two : (2 : L) ≠ 0) (g) : (frame c h t g).trace = t g := by
  rw [Matrix.trace_fin_two]
  change a c t g + d c t g = _
  unfold a d
  field_simp
  ring

lemma known (two : (2 : L) ≠ 0) (V : G → Matrix (Fin 2) (Fin 2) L)
    (mul : ∀ g k, V (g*k) = V g * V k)
    (tr : ∀ g, t g = (V g).trace)
    (sgn : V c = !![1, 0; 0, -1])
    (one : V h 0 1 = 1)
    (nz : V h 1 0 ≠ 0) :
    test c h t ∧ ∀ g, frame c h t g = V g := by
  have ha g : a c t g = V g 0 0 := by
    simp only [a, tr, mul, sgn, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    field_simp
    ring
  have hd g : d c t g = V g 1 1 := by
    simp only [d, tr, mul, sgn, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    field_simp
    ring
  have hi' g : hi c h t g = V g 0 1 * V h 1 0 := by
    simp [hi, ha, mul, Matrix.mul_apply, Fin.sum_univ_two]
  have lo' g : lo c h t g = V g 1 0 := by
    simp [lo, hd, mul, Matrix.mul_apply, Fin.sum_univ_two, one]
  refine ⟨by simpa [test, hi', lo', one] using nz, fun g => ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame, ha, hd, hi', lo', one, nz]

variable {M : Type} [AddCommGroup M] [Module L M]
variable (U : G →* End L M) (S : Submodule L M)

/-- Mirroring assumptions. -/
structure Glass (χ : G → L) : Prop where
  two : (2 : L) ≠ 0
  bar : c * c = 1
  flip : ∀ g, χ (c*g) = -χ g
  peg : test c h t
  move : ∀ g, ∀ x ∈ S, U g x ∈ S
  rule : ∀ g, ∀ x ∈ S, U g x + χ g • U g⁻¹ x = t g • x

private def p : End L M := (2 : L)⁻¹ • (1 + U c)
private def n : End L M := (2 : L)⁻¹ • (1 - U c)

variable {c h t U S} {χ : G → L}

namespace Glass

private lemma p_mem (hS : ∀ g, ∀ x ∈ S, U g x ∈ S) {x} (hx : x ∈ S) :
    p c U x ∈ S := S.smul_mem _ (S.add_mem hx (hS c _ hx))

private lemma n_mem (hS : ∀ g, ∀ x ∈ S, U g x ∈ S) {x} (hx : x ∈ S) :
    n c U x ∈ S := S.smul_mem _ (S.sub_mem hx (hS c _ hx))

variable (r : Glass c h t U S χ)
include r

private lemma sum (x) : p c U x + n c U x = x := by
  simp only [p, n, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, End.one_apply]
  match_scalars
  · have := r.two
    field_simp
    ring
  · ring

private lemma c_p (x) : U c (p c U x) = p c U x := by
  simp [p, ← End.mul_apply, ← map_mul, r.bar, add_comm]

private lemma c_n (x) : U c (n c U x) = -n c U x := by
  simp only [n, LinearMap.smul_apply, LinearMap.sub_apply, End.one_apply]
  rw [map_smul, map_sub, ← End.mul_apply, ← map_mul, r.bar, map_one, End.one_apply]
  module

private lemma diagonal_p (g) {x} (hx : x ∈ S) (hcx : U c x = x) :
    p c U (U g x) = a c t g • x := by
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right r.bar
  have e := r.rule (c*g) x hx
  rw [r.flip, mul_inv_rev, hci, map_mul, map_mul, End.mul_apply, End.mul_apply, hcx] at e
  change (2 : L)⁻¹ • (U g x + U c (U g x)) = _
  rw [a, div_eq_mul_inv]
  linear_combination (norm := module)
    (2 : L)⁻¹ • (e + r.rule g x hx)

private lemma diagonal_n (g) {x} (hx : x ∈ S) (hcx : U c x = -x) :
    n c U (U g x) = d c t g • x := by
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right r.bar
  have e := r.rule (c*g) x hx
  rw [r.flip, mul_inv_rev, hci, map_mul, map_mul, End.mul_apply, End.mul_apply, hcx, map_neg] at e
  change (2 : L)⁻¹ • (U g x - U c (U g x)) = _
  rw [d, div_eq_mul_inv]
  linear_combination (norm := module)
    (2 : L)⁻¹ • (r.rule g x hx - e)

private lemma high (g) {x} (hx : x ∈ S) (hcx : U c x = x) :
    p c U (U g (n c U (U h x))) = hi c h t g • x := by
  have e := r.sum (U h x)
  rw [r.diagonal_p h hx hcx] at e
  rw [eq_sub_of_add_eq' e, map_sub, ← End.mul_apply, ← map_mul, map_smul]
  rw [map_sub, map_smul, r.diagonal_p _ hx hcx, r.diagonal_p _ hx hcx]
  unfold hi
  module

private lemma low (g) {x} (hx : x ∈ S) (hcx : U c x = -x) :
    n c U (U g (p c U (U h x))) = lo c h t g • x := by
  have e := r.sum (U h x)
  rw [r.diagonal_n h hx hcx] at e
  rw [eq_sub_of_add_eq e, map_sub, ← End.mul_apply, ← map_mul, map_smul]
  rw [map_sub, map_smul, r.diagonal_n _ hx hcx, r.diagonal_n _ hx hcx]
  unfold lo
  module

private lemma plus {B : Submodule L M} (hB : ∀ g, ∀ x ∈ B, U g x ∈ B) (hb : ¬S ≤ B) :
    ∃ x ∈ S, x ∉ B ∧ U c x = x := by
  by_contra hf
  have hp (x) (hx : x ∈ S) : p c U x ∈ B := by
    by_contra hno
    exact hf ⟨_, p_mem r.move hx, hno, r.c_p _⟩
  refine hb (fun x hx => ?_)
  rw [← r.sum x]
  refine B.add_mem (hp x hx) ((B.smul_mem_iff r.peg.2).mp ?_)
  rw [← r.low h (n_mem r.move hx) (r.c_n x)]
  exact n_mem hB (hB _ _ (hp _ (r.move _ _ (n_mem r.move hx))))

omit r in
private def cross (x y : M) : (Fin 2 → L) →ₗ[L] M where
  toFun z := z 0 • x + z 1 • y
  map_add' := by intro z z'; simp only [Pi.add_apply]; module
  map_smul' := by intro z z'; simp [mul_smul]

omit r in
private lemma cross_apply (x y : M) (z : Fin 2 → L) :
    cross x y z = z 0 • x + z 1 • y := rfl

private lemma clean {B : Submodule L M} (hB : ∀ g, ∀ x ∈ B, U g x ∈ B)
    {x y} (xb : x ∉ B) (xc : U c x = x) (yb : y ∉ B) (yc : U c y = -y)
    (z : Fin 2 → L) (hz : cross x y z ∈ B) : z = 0 := by
  rw [cross_apply] at hz
  have h1 := B.add_mem hz (hB c _ hz)
  have e : z 0 • x + z 1 • y + U c (z 0 • x + z 1 • y) = (2 : L) • (z 0 • x) := by
    rw [map_add, map_smul, map_smul, xc, yc]
    module
  rw [e, B.smul_mem_iff r.two] at h1
  have e0 : z 0 = 0 := by
    by_contra hn
    exact xb ((B.smul_mem_iff hn).mp h1)
  rw [e0, zero_smul, zero_add] at hz
  ext i
  fin_cases i
  · exact e0
  · by_contra hn
    exact yb ((B.smul_mem_iff hn).mp hz)

/-- A copy detected modulo `B`. -/
lemma copy {B : Submodule L M} (hB : ∀ g, ∀ x ∈ B, U g x ∈ B) (hb : ¬S ≤ B) :
    ∃ e : (Fin 2 → L) →ₗ[L] M,
      (∀ z, e z ∈ S) ∧ (∀ z, e z ∈ B → z = 0) ∧
      (∀ g z, U g (e z) = e (frame c h t g *ᵥ z)) ∧
      (∀ z, U c (e z) = e (!![1, 0; 0, -1] *ᵥ z)) := by
  obtain ⟨x, hx, xb, xc⟩ := r.plus hB hb
  let y := (hi c h t h)⁻¹ • n c U (U h x)
  have hy : y ∈ S := S.smul_mem (hi c h t h)⁻¹ (n_mem r.move (r.move h _ hx))
  have yc : U c y = -y := by unfold y; rw [map_smul, r.c_n, smul_neg]
  have yp (g) : p c U (U g y) = (hi c h t g / hi c h t h) • x := by
    unfold y
    rw [map_smul, map_smul, r.high _ hx xc]
    module
  have yp' : p c U (U h y) = x := by rw [yp, div_self r.peg.1, one_smul]
  have yb : y ∉ B := by
    intro hn
    exact xb (yp' ▸ p_mem hB (hB h y hn))
  have xn (g) : n c U (U g x) = lo c h t g • y := by
    conv => lhs; rw [← yp']
    exact r.low _ hy yc

  refine ⟨cross x y, (fun z => S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hy)),
    r.clean hB xb xc yb yc, ?_, ?_⟩
  · intro g z
    rw [cross_apply, map_add, map_smul, map_smul, cross_apply]
    rw [← r.sum (U g x), ← r.sum (U g y)]
    rw [r.diagonal_p g hx xc, r.diagonal_n g hy yc, xn, yp]
    simp [Matrix.mulVec, frame, dotProduct, Fin.sum_univ_two]
    module
  · intro z
    rw [cross_apply, map_add, map_smul, map_smul, cross_apply, xc, yc]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

omit r in
lemma square_entry (A : Matrix (Fin 2) (Fin 2) L) :
    (A * (A.trace • (1 : Matrix (Fin 2) (Fin 2) L) - A)) 0 0 = A.det := by
  simp [Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

lemma shapes (hne : S ≠ ⊥) :
    frame c h t 1 = 1 ∧
    (∀ g k, frame c h t (g*k) = frame c h t g * frame c h t k) ∧
    frame c h t c = !![1, 0; 0, -1] ∧
    ∀ g, (frame c h t g).det = χ g := by
  obtain ⟨e, heS, hej, he, hec⟩ := r.copy (B := ⊥) (by simp) (mt le_bot_iff.mp hne)
  have inj := (injective_iff_map_eq_zero e).mpr hej
  have one : frame c h t 1 = 1 := by
    refine Matrix.ext_of_mulVec_single fun i => inj ?_
    rw [← he, map_one, End.one_apply, Matrix.one_mulVec]
  have mul g k : frame c h t (g*k) = frame c h t g * frame c h t k := by
    refine Matrix.ext_of_mulVec_single fun i => inj ?_
    rw [← he, map_mul, End.mul_apply, he k, he g, Matrix.mulVec_mulVec]
  refine ⟨one, mul, Matrix.ext_of_mulVec_single (fun i =>
    inj ((he c _).symm.trans (hec _))), fun g => ?_⟩
  have adj : frame c h t g + χ g • frame c h t g⁻¹ = t g • 1 := by
    refine Matrix.ext_of_mulVec_single fun i => inj ?_
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [map_add, map_smul, map_smul, ← he, ← he]
    exact r.rule _ _ (heS _)
  rw [← square_entry, trace c h t r.two, ← eq_sub_of_add_eq' adj]
  rw [Matrix.mul_smul, ← mul, mul_inv_cancel, one]
  simp
