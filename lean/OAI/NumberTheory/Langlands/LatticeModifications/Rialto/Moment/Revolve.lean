module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Plane

/-!
# Change of cost-table variable

Here `A` is the bare normal polynomial (degree `a`), `B` that
for the marked inclusion *inside* the bare center (degree
`b`, constant coefficient the graph class). The final center
normal calculation uses their product, of degree `m = a+b`.
All in the vertical indeterminate with sign such that these are
monic.

`revolve` is the following homogeneous transfer operator on
polynomials in the horizontal variables and one vertical variable,
linear over the horizontal-variable subring:

* Reduce modulo V A(V) B(V), and take the V^m coefficient;
* Multiply it by A(V) B(0).

Use of A(V), rather than V^a which gives equivalent degree
evaluations, helps with the integration-by-parts proof of transfer.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment

open MvPolynomial

variable {ι : Type}

def revolve (m : ℕ) (A B : Plane ι) : Plane ι →ₗ[ℝ] Plane ι :=
  (A * readout hor 0 B) • (place.toLinearMap.comp (lower m (A * B)))

lemma revolve_place (m : ℕ) (A B p : Plane ι) (x : Leaf ι) :
    revolve m A B (p * place x) = revolve m A B p * place x := by
  change (_ : Plane ι) * place (lower _ _ _) = (_ * place _) * _
  rw [lower_place, map_mul]
  simp only [mul_assoc]

lemma revolve_small {m} {A B : Plane ι} (h : Upright m (A * B))
    {n} {p} (hp : IsHomogeneous p n) (hn : n < m) :
    revolve m A B p = 0 := by
  simp [revolve, h.lower_small hp hn]

lemma revolve_homogeneous {a b} {A B : Plane ι} (ha : Upright a A) (hb : Upright b B)
    {n} {p} (hp : IsHomogeneous p n) :
    IsHomogeneous (revolve (a + b) A B p) n := by
  rcases lt_or_ge n (a + b) with hn|hn
  · rw [revolve_small (ha.mul hb) hp hn]
    exact isHomogeneous_zero ..
  · have hg : (readout hor 0 B).IsHomogeneous b := by
      rw [← one_mul b]
      unfold readout
      refine hb.homogeneous.aeval _ ?_
      rintro (_|i)
      · exact isHomogeneous_zero ..
      · exact homogeneous_hor _
    simpa [revolve, Nat.add_sub_of_le hn] using
      (ha.homogeneous.mul hg).mul (homogeneous_place ((ha.mul hb).lower_homogeneous hp))

lemma revolve_top {m} {A B : Plane ι} (h : Upright m (A * B)) :
    revolve m A B (ver ^ m) = A * readout hor 0 B := by
  simp [revolve, h.lower_ver]

lemma revolve_root {m} {A B : Plane ι} (h : Upright m (A * B)) :
    revolve m A B (A * B) = A * readout hor 0 B := by
  simp [revolve, h.lower_self]

lemma revolve_zero {m} {A B : Plane ι} (h : Upright m (A * B)) (p) :
    revolve m A B (A * B * ver * p) = 0 := by
  simp [revolve, h.lower_zero]

variable {R : Type*} [CommRing R] [Algebra ℝ R] (x : ι → R)

lemma dv_readout (y z : R) (p : Plane ι) :
    y - z ∣ readout x y p - readout x z p := by
  unfold readout
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ ih jh =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add ih jh
  | mul_X p i ih =>
    have mul_sub_mul (a b c d : R) : a * b - c * d = a * (b - d) + (a - c) * d := by ring
    rw [map_mul, map_mul, aeval_X, aeval_X, mul_sub_mul]
    refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_left ih _)
    cases i <;> simp

@[simp] lemma readout_readout (y : R) (v p : Plane ι) :
    readout x y (readout hor v p) = readout x (readout x y v) p := by
  have h : (readout x y).comp (readout hor v) = readout x (readout x y v) := by
    ext i
    cases i <;> simp [readout, hor]
  exact DFunLike.congr_fun h _

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment
