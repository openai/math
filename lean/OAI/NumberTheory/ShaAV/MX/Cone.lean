module

public import OAI.NumberTheory.ShaAV.Line.Standard

/-!
# Cone laws

Bookkeeping for duplication, the biquadratic law and linear forms
on raw coordinate vectors. Used for the grid separator and for
local records of the transfers.
-/

@[expose] public section
noncomputable section

namespace SAV.MX.Cone

open MvPolynomial hiding X

variable (X : AV)
variable {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

def dot (b : X.ι → ℂ) (u : X.ι → R) : R :=
  ∑ i, algebraMap ℂ R (b i) * u i

def step (u : X.ι → R) : X.ι → R :=
  fun i => aeval u (X.dup i)

def iter (l : ℕ) : (X.ι → R) → (X.ι → R) :=
  (step X)^[l]

def pair (u v : X.ι → R) (i j : X.ι) : R :=
  aeval (fun k => u (ofLex k).1 * v (ofLex k).2) (X.addPoly i j)

variable (b : X.ι → ℂ) (u v : X.ι → R)

lemma iter_zero : iter X 0 u = u := rfl

lemma iter_add (l k : ℕ) : iter X (l + k) u = iter X l (iter X k u) :=
  Function.iterate_add_apply ..

lemma iter_succ (l : ℕ) : iter X (l + 1) u = step X (iter X l u) :=
  Function.iterate_succ_apply' ..

section

variable (f : R →ₐ[ℂ] S)
variable {u v} {x y : X.ι → S}

lemma map_dot (h : ∀ i, f (u i) = x i) : f (dot X b u) = dot X b x := by
  simp only [dot, map_sum, map_mul, AlgHom.commutes, h]

lemma map_iter (h : ∀ i, f (u i) = x i) (l : ℕ) :
    ∀ i, f (iter X l u i) = iter X l x i := by
  induction l with
  | zero => exact h
  | succ l ih =>
    intro i
    rw [iter_succ, iter_succ]
    simp only [step, comp_aeval_apply, ih]

lemma map_pair (hu : ∀ i, f (u i) = x i) (hv : ∀ i, f (v i) = y i) (i j : X.ι) :
    f (pair X u v i j) = pair X x y i j := by
  simp only [pair, comp_aeval_apply, map_mul, hu, hv]

end

lemma dot_zero : dot X (R := R) b 0 = 0 := by simp [dot]

lemma dot_cplx (u : X.ι → ℂ) : dot X b u = b ⬝ᵥ u := rfl

lemma dot_smul (r : R) : dot X b (r • u) = r * dot X b u := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm ..

private lemma scale {ι : Type*} {p : MvPolynomial ι ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) (r : R) (u : ι → R) :
    aeval (r • u) p = r ^ n * aeval u p := by
  have e := (hp.map (algebraMap ℂ R)).eval_smul r u
  rw [eval_map, eval_map] at e
  exact e

variable [X.Standard]

lemma step_smul (r : R) : step X (r • u) = r ^ 4 • step X u :=
  funext fun i => scale (X.dup_homogeneous i) r u

lemma pair_smul (r s : R) (i j : X.ι) :
    pair X (r • u) (s • v) i j = (r * s)^2 * pair X u v i j := by
  rw [pair, pair, ← scale (X.addPoly_homogeneous i j)]
  congr 2
  funext k
  exact mul_mul_mul_comm r _ s _

lemma iter_smul (r : R) (l : ℕ) : iter X l (r • u) = r ^ (4 ^ l : ℕ) • iter X l u := by
  induction l with
  | zero => rw [iter_zero, iter_zero, pow_zero, pow_one]
  | succ l ih =>
    rw [iter_succ, ih, step_smul, iter_succ, pow_succ _ l, pow_mul]

lemma iter_all_zero (l : ℕ) : iter X (R := R) l 0 = 0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [iter_succ, ih]
    simpa using step_smul X 0 (0 : R)

end SAV.MX.Cone
