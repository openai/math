module

public import OAI.NumberTheory.ShaAV.MX.Cone
import OAI.NumberTheory.ShaAV.MX.RI.Words
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# A polynomial grid separator

Fix level `l` and consider pairs in the same `2^l` fiber. We want
a ratio that is exactly one on the diagonal and zero on unequal
pairs. Crucially, its denominators should only involve the two
copies of the frame; this way we don't introduce new poles or need
to invert any other series.

Here we construct the numerator using cone laws, and expand it
in word pairs. Each factor tests for one 2-torsion difference at
some intermediate level `k < l`:

* Do `k` duplications on `x` and `y`.
* Apply the biquadratic law. Pair the "minus" side (corresponding
  to `2^k` times the difference) with a linear form `L` evaluating
  to 1 at zero and killing the given nonzero 2-torsion point.
  This gives a single vector supported on the "plus" side.
* Do the remaining `l - (k+1)` duplications and pair with the
  pole form. Square the result. This achieves bidegree `(4^l,4^l)`.

The identities (proved separately) pertain to actual points and
arcs: on the diagonal the middle step acts by one duplication,
whereas it gives zero if it detects the targeted difference.
-/

noncomputable section

namespace SAV.MX.GridRI

open Cone

variable (X : AV)
variable {R : Type*} [CommRing R] [Algebra ℂ R]

@[expose] public section

def contract (L : X.ι → ℂ) (x y : X.ι → R) (i : X.ι) : R :=
  dot X L (pair X x y i)

def factor {l : ℕ} (b L : X.ι → ℂ) (k : Fin l) (x y : X.ι → R) : R :=
  dot X b (iter X (l - (k.val+1))
    (contract X L (iter X k.val x) (iter X k.val y))) ^ 2

/-- Separator numerator; `T` indexes the tests used at each level. -/
def separator {T : Type*} [Fintype T] (l : ℕ)
    (b : X.ι → ℂ) (L : T → X.ι → ℂ) (x y : X.ι → R) : R :=
  ∏ p : Fin l × T, factor X b (L p.2) p.1 x y

abbrev Upstairs (l m : ℕ) := Fin (4 ^ l * m) → X.ι

/-- Coefficients `c` give the expansion over `R`. -/
def Expansion (R : Type*) [CommRing R] [Algebra ℂ R]
    {T : Type*} [Fintype T] (l m : ℕ)
    (b : X.ι → ℂ) (L : T → X.ι → ℂ)
    (c : Upstairs X l m → Upstairs X l m → ℂ) : Prop :=
  ∀ x y : X.ι → R, separator X l b L x y =
    ∑ a, (∏ i, x (a i)) * ∑ t, algebraMap ℂ R (c a t) * ∏ i, y (t i)

end

variable {T : Type*} [Fintype T] {l : ℕ}

private lemma map_separator (b : X.ι → ℂ) (L : T → X.ι → ℂ)
    {S : Type*} [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S)
    {x y : X.ι → R} {u v : X.ι → S}
    (hx : ∀ i, f (x i) = u i) (hy : ∀ i, f (y i) = v i) :
    f (separator X l b L x y) = separator X l b L u v := by
  unfold separator
  rw [map_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold factor
  rw [map_pow]
  refine congrArg (· ^ 2) (map_dot X b f (map_iter X f (fun i => ?_) _))
  exact map_dot X _ f (map_pair X f (map_iter X f hx _) (map_iter X f hy _) i)

section mem

open MvPolynomial hiding X

variable {O : Subring ℂ} {M N : Submodule O R}

private lemma prod_mem_pow {α : Type*} [Fintype α] {f : α → R}
    (h : ∀ i, f i ∈ M) : ∏ i, f i ∈ M ^ Fintype.card α := by
  rw [Submodule.pow_eq_span_pow_set]
  exact Submodule.subset_span (Set.mem_pow_iff_prod.mpr
    ⟨_, fun _ => h _, (Fintype.equivFin α).symm.prod_comp f⟩)

private lemma aeval_pow {α : Type*} [Fintype α] {p : MvPolynomial α ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (hc : ∀ e, p.coeff e ∈ O)
    {v : α → R} (hv : ∀ i, v i ∈ M) :
    aeval v p ∈ M ^ d := by
  obtain ⟨c, hc', rfl⟩ := exists_words (· ∈ O) O.zero_mem hp hc
  rw [map_sum]
  refine Submodule.sum_mem _ fun w _ => ?_
  simp only [map_smul, map_prod, aeval_X]
  exact Submodule.smul_mem _ (⟨_, hc' w⟩ : O) (by
    simpa only [Fintype.card_fin] using prod_mem_pow (fun i => hv (w i)))

private lemma dot_mem {b : X.ι → ℂ} {v : X.ι → R}
    (hb : ∀ i, b i ∈ O) (hv : ∀ i, v i ∈ M) :
    dot X b v ∈ M := by
  refine M.sum_mem fun i _ => ?_
  rw [← Algebra.smul_def]
  exact M.smul_mem (⟨_, hb i⟩ : O) (hv i)

variable [X.Standard]
variable (hd : ∀ i d, (X.dup i).coeff d ∈ O)
include hd

private lemma iter_mem {x : X.ι → R} (hx : ∀ i, x i ∈ M) (k : ℕ) :
    ∀ i, iter X k x i ∈ M ^ (4 ^ k : ℕ) := by
  induction k with
  | zero => simpa only [iter_zero, pow_zero, pow_one] using hx
  | succ k ih =>
    intro i
    rw [iter_succ, pow_succ, pow_mul]
    exact aeval_pow (X.dup_homogeneous i) (hd i) ih

variable (ha : ∀ i j d, (X.addPoly i j).coeff d ∈ O)
variable {b : X.ι → ℂ} (hb : ∀ i, b i ∈ O)
include ha hb

private lemma factor_mem {L : X.ι → ℂ} (hL : ∀ i, L i ∈ O)
    (k : Fin l) {x y : X.ι → R} (hx : ∀ i, x i ∈ M) (hy : ∀ i, y i ∈ N) :
    factor X b L k x y ∈ (M * N) ^ (4 ^ l : ℕ) := by
  let r := l - (k.val + 1)
  have e : (4 ^ l : ℕ) = 4 ^ k.val * 2 * 4 ^ r * 2 := by
    calc
      _ = 4 ^ (k.val + 1 + r) := congrArg (4 ^ ·) (by dsimp [r]; omega)
      _ = _ := by rw [pow_add, pow_succ]; ring
  rw [e, pow_mul, pow_mul, pow_mul, mul_pow]
  refine Submodule.pow_mem_pow _ (dot_mem X hb (iter_mem X hd (fun i => ?_) _)) _
  refine dot_mem X hL (fun j => ?_)
  exact aeval_pow (X.addPoly_homogeneous i j) (ha i j) (fun _ =>
    Submodule.mul_mem_mul (iter_mem X hd hx _ _) (iter_mem X hd hy _ _))

private lemma separator_mem {L : T → X.ι → ℂ} (hL : ∀ t i, L t i ∈ O)
    {x y : X.ι → R} (hx : ∀ i, x i ∈ M) (hy : ∀ i, y i ∈ N) :
    separator X l b L x y ∈ (M * N) ^ (4 ^ l * Fintype.card (Fin l × T)) := by
  rw [pow_mul]
  exact prod_mem_pow (fun p => factor_mem X hd ha hb (hL p.2) p.1 hx hy)

end mem

private lemma extract {O : Subring ℂ} {ι : Type*} [Fintype ι]
    (x y : ι → R) (d : ℕ) (z : R)
    (h : z ∈ (Submodule.span O (Set.range x) * Submodule.span O (Set.range y)) ^ d) :
    ∃ c : (Fin d → ι) → (Fin d → ι) → ℂ,
      (∀ a t, c a t ∈ O) ∧ z =
        ∑ a, (∏ i, x (a i)) * ∑ t, algebraMap ℂ R (c a t) * ∏ i, y (t i) := by
  rw [Submodule.span_mul_span, Submodule.span_pow] at h
  let f (p : (Fin d → ι) × (Fin d → ι)) :=
    (∏ i, x (p.1 i)) * ∏ i, y (p.2 i)
  have hh : z ∈ Submodule.span O (Set.range f) := by
    refine Submodule.span_mono ?_ h
    intro w hw
    obtain ⟨g, hg, rfl⟩ := Set.mem_pow_iff_prod.mp hw
    have e (i) : ∃ a t, x a * y t = g i := by
      obtain ⟨_, ⟨a, rfl⟩, _, ⟨t, rfl⟩, he⟩ := hg i
      exact ⟨a, t, he⟩
    choose a t he using e
    exact ⟨(a, t), by simp only [f, ← Finset.prod_mul_distrib, he]⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hh
  refine ⟨fun a t => (c (a,t) : ℂ), fun _ _ => (c _).property, ?_⟩
  rw [← hc, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (c (a,t) : ℂ) • ((∏ i, x (a i)) * ∏ i, y (t i)) = _
  rw [Algebra.smul_def, mul_left_comm]

/-- Expand the separator numerator over the subring containing
the coefficients used in its construction. -/
public theorem expansion [X.Standard]
    (R : Type*) [CommRing R] [Algebra ℂ R]
    (O : Subring ℂ) (l m : ℕ) (hm : m = Fintype.card (Fin l × T))
    (b : X.ι → ℂ) (L : T → X.ι → ℂ)
    (hd : ∀ i d, (X.dup i).coeff d ∈ O)
    (ha : ∀ i j d, (X.addPoly i j).coeff d ∈ O)
    (hb : ∀ i, b i ∈ O) (hL : ∀ t i, L t i ∈ O) :
    ∃ c, Expansion X R l m b L c ∧ ∀ a t, c a t ∈ O := by
  subst m
  let A := ((X.ι → R) × (X.ι → R)) → R
  let x : X.ι → A := fun i p => p.1 i
  let y : X.ι → A := fun i p => p.2 i
  obtain ⟨c, hc, e⟩ := extract x y _ (separator X l b L x y)
    (separator_mem X hd ha hb hL
      (fun i => Submodule.subset_span (Set.mem_range_self i))
      (fun i => Submodule.subset_span (Set.mem_range_self i)))
  refine ⟨c, fun u v => ?_, hc⟩
  let f : A →ₐ[ℂ] R := Pi.evalAlgHom ℂ _ (u,v)
  have hx (i) : f (x i) = u i := rfl
  have hy (i) : f (y i) = v i := rfl
  rw [← map_separator X b L f hx hy, e]
  simp only [map_sum, map_mul, map_prod, hx, hy, AlgHom.commutes]

end SAV.MX.GridRI
