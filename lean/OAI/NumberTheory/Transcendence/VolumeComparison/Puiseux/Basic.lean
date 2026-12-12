module

public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Series on a common Puiseux mesh in finitely many variables

Formal series with coordinatewise pole bounds = Hahn series on a grid.
Indeed a lower (coordinatewise) bound on the exponents suffices
(`Puiseux.ofCoeff`); conversely PWO support projects to each coordinate.

* Index variables by `J`; think root variables (on some common mesh).
* Exponents here are integer **numerators**.
* `Absolute σ z f`: can evaluate at these root arguments, with
  coefficients mapped into a normed field by σ (if not complete,
  take the value in its completion after remapping). Zero arguments
  allowed, just assuming corresponding exponents nonnegative.

Related work: MumfordTate.Laurent for one variable, Geo.QC.Series for
complex-analytic Laurent expansion with parameters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

abbrev Puiseux (J K : Type*) [Zero K] := HahnSeries (J → ℤ) K

namespace Puiseux

open HahnSeries

variable {J K : Type*}

/-- Every coefficient function with a pole bound. -/
def ofCoeff [Zero K] [Finite J] (f : (J → ℤ) → K) (h : BddBelow (Function.support f)) :
    Puiseux J K :=
  ⟨f, by
    obtain ⟨m, hm⟩ := h
    refine (Set.IsPWO.pi (s := fun j => Set.Ici (m j)) fun j =>
      Set.IsWF.isPWO (bddBelow_Ici).wellFoundedOn_lt).mono ?_
    exact fun _ hI j _ => hm hI j⟩

@[simp]
theorem coeff_ofCoeff [Zero K] [Finite J] (f : (J → ℤ) → K) (h) :
    (ofCoeff f h).coeff = f := rfl

theorem bddBelow [Zero K] (f : Puiseux J K) : BddBelow f.support := by
  rcases f.support.eq_empty_or_nonempty with he|hf
  · simp [he]
  have hj (j : J) : BddBelow ((fun x => x j) '' f.support) :=
    (f.isPWO_support.image_of_monotoneOn (fun _ _ _ _ h => h j)).isWF |> fun h =>
      ⟨h.min (hf.image _), fun _ ht => h.min_le _ ht⟩
  choose m hm using hj
  exact ⟨m, fun I hI j => hm j (Set.mem_image_of_mem _ hI)⟩

section Conv
open Filter

variable [CommRing K]

/-- Convolution involves only finitely many pairs. The sum identity
works eventually for inclusion of arbitrary finite sets.
Thus common finite ranges can be used in matrix calculations. -/
theorem eventually_conv (f g : Puiseux J K) (a : J → ℤ) :
    ∀ᶠ s : Finset (J → ℤ) in atTop,
      (∀ i, i ∈ f.support → a - i ∈ g.support → i ∈ s) ∧
      (f * g).coeff a = ∑ i ∈ s, f.coeff i * g.coeff (a - i) := by
  classical
  let t := Finset.antidiagonal f.isPWO_support g.isPWO_support a
  filter_upwards [eventually_ge_atTop (t.image Prod.fst)] with s hs
  have mem (i) (hi : i ∈ f.support) (hj : a - i ∈ g.support) :
      i ∈ t.image Prod.fst :=
    Finset.mem_image.mpr ⟨(i,a-i),
      Finset.mem_antidiagonal.mpr ⟨hi, hj, add_sub_cancel ..⟩, rfl⟩
  have right (p) (hp : p ∈ t) : a - p.1 = p.2 :=
    sub_eq_of_eq_add' (Finset.mem_antidiagonal.mp hp).2.2.symm
  refine ⟨fun i h k => hs (mem i h k), ?_⟩
  rw [coeff_mul, ← Finset.sum_subset hs]
  · rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun p hp => by rw [right p hp]
    · exact fun p hp q hq e => Prod.ext e (by rw [← right p hp, ← right q hq, e])
  · intro i _ hi
    by_cases h : f.coeff i = 0
    · rw [h, zero_mul]
    have H : g.coeff (a - i) = 0 := by
      by_contra h'
      exact hi (mem i h h')
    rw [H, mul_zero]

end Conv

variable [CommRing K] {W : Type*} [NormedField W] [Fintype J]

/-- A Laurent monomial at a root argument. -/
def mon {A : Type*} [DivisionCommMonoid A] (z : J → A) (i : J → ℤ) : A :=
  ∏ j, z j ^ i j

def term (σ : K →+* W) (z : J → W) (f : Puiseux J K) (i : J → ℤ) : W :=
  σ (f.coeff i) * mon z i

def eval (σ : K →+* W) (z : J → W) (f : Puiseux J K) : W :=
  ∑' i, term σ z f i

structure Absolute (σ : K →+* W) (z : J → W) (f : Puiseux J K) : Prop where
  regular : ∀ i ∈ f.support, ∀ j, z j = 0 → 0 ≤ i j
  summable : Summable (fun i => ‖term σ z f i‖)

@[simp] theorem mon_zero {A : Type*} [DivisionCommMonoid A] (z : J → A) :
    mon z 0 = 1 := by simp [mon]

theorem mon_add {A : Type*} [CommGroupWithZero A] {z : J → A} {i k : J → ℤ}
    (hi : ∀ j, z j = 0 → 0 ≤ i j) (hk : ∀ j, z j = 0 → 0 ≤ k j) :
    mon z (i + k) = mon z i * mon z k := by
  unfold mon
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Pi.add_apply]
  by_cases hz : z j = 0
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hi j hz)
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hk j hz)
    rw [hn, hm, ← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
  · exact zpow_add₀ hz _ _

variable {σ : K →+* W} {z : J → W} {f g : Puiseux J K}

@[simp] theorem term_zero (i) : term σ z 0 i = 0 := by simp [term]

theorem term_add (i) : term σ z (f + g) i = term σ z f i + term σ z g i := by
  simp [term, add_mul]

theorem term_neg (i) : term σ z (-f) i = -term σ z f i := by simp [term]

@[simp] theorem absolute_zero : Absolute σ z 0 := by constructor <;> simp

@[simp] theorem eval_zero : eval σ z 0 = 0 := by simp [eval]

theorem Absolute.hasSum [CompleteSpace W] (hf : Absolute σ z f) :
    HasSum (term σ z f) (eval σ z f) := hf.summable.of_norm.hasSum

theorem Absolute.add (hf : Absolute σ z f) (hg : Absolute σ z g) :
    Absolute σ z (f + g) where
  regular i hi := (support_add_subset f g hi).elim (hf.regular i) (hg.regular i)
  summable := (hf.summable.add hg.summable).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => by rw [term_add]; exact norm_add_le ..)

theorem Absolute.neg (hf : Absolute σ z f) : Absolute σ z (-f) where
  regular i hi := hf.regular i (support_neg_subset f hi)
  summable := by simpa only [term_neg, norm_neg] using hf.summable

theorem eval_add [CompleteSpace W] (hf : Absolute σ z f) (hg : Absolute σ z g) :
    eval σ z (f + g) = eval σ z f + eval σ z g := by
  simp_rw [eval, term_add]
  exact (hf.hasSum.add hg.hasSum).tsum_eq

@[simp] theorem eval_neg : eval σ z (-f) = -eval σ z f := by
  simp only [eval, term_neg, tsum_neg]

theorem absolute_single {i : J → ℤ} (c : K) (hi : ∀ j, z j = 0 → 0 ≤ i j) :
    Absolute σ z (single i c) := by
  classical
  constructor
  · intro k hk
    by_cases h : i = k
    · exact h ▸ hi
    · simp [Ne.symm h] at hk
  · refine (hasSum_single i (fun k h => ?_)).summable
    simp [term, h]

@[simp] theorem eval_single (i) (c) :
    eval σ z (single i c) = σ c * mon z i := by
  classical
  unfold eval
  rw [tsum_eq_single i]
  · simp [term]
  intro k h
  simp [term, h]

@[simp] theorem absolute_C (c) : Absolute σ z (C c) := absolute_single c fun _ _ => le_rfl

@[simp] theorem absolute_one : Absolute σ z 1 := by simpa using (absolute_C (σ := σ) (z := z) 1)

@[simp] theorem eval_C (c) : eval σ z (C c) = σ c := by
  rw [show C c = single (0 : J → ℤ) c from rfl, eval_single, mon_zero, mul_one]

@[simp] theorem eval_one : eval σ z 1 = 1 := by rw [← C_one, eval_C, map_one]

open Filter in
theorem Absolute.term_mul (hf : Absolute σ z f) (hg : Absolute σ z g) (a) :
    HasSum (fun i => term σ z f i * term σ z g (a-i)) (term σ z (f*g) a) := by
  apply tendsto_nhds_of_eventually_eq
  change ∀ᶠ s in atTop, ∑ i ∈ s, _ = _
  filter_upwards [eventually_conv f g a] with s h
  unfold term
  rw [h.2, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, mul_mul_mul_comm]
  by_cases hi : f.coeff i = 0
  · simp [hi]
  by_cases hj : g.coeff (a-i) = 0
  · simp [hj]
  rw [← mon_add (hf.regular _ hi) (hg.regular _ hj), add_sub_cancel]

/-- Reindex the double sum in a convolution product. -/
def splitPair {G : Type*} [AddCommGroup G] : G × G ≃ G × G where
  toFun x := (x.2, x.1-x.2)
  invFun y := (y.1+y.2, y.1)
  left_inv _ := by simp
  right_inv _ := by simp

theorem Absolute.mul (hf : Absolute σ z f) (hg : Absolute σ z g) :
    Absolute σ z (f*g) where
  regular a ha := by
    obtain ⟨i,hi,k,hk,rfl⟩ := support_mul_subset ha
    exact fun j h => add_nonneg (hf.regular i hi j h) (hg.regular k hk j h)
  summable := by
    have H := splitPair.summable_iff.mpr (hf.summable.mul_norm hg.summable)
    refine H.prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun a =>
      (hf.term_mul hg a).norm_le_of_bounded (H.prod_factor a).hasSum fun _ => le_rfl

theorem eval_mul [CompleteSpace W] (hf : Absolute σ z f) (hg : Absolute σ z g) :
    eval σ z (f*g) = eval σ z f * eval σ z g :=
  ((splitPair.hasSum_iff.mpr (hf.hasSum.mul hg.hasSum
    (hf.summable.mul_norm hg.summable).of_norm)).prod_fiberwise (hf.term_mul hg)).tsum_eq

def absoluteRing (σ : K →+* W) (z : J → W) : Subring (Puiseux J K) where
  carrier := {f | Absolute σ z f}
  zero_mem' := absolute_zero
  one_mem' := absolute_one
  add_mem' := Absolute.add
  neg_mem' := Absolute.neg
  mul_mem' := Absolute.mul

def evalRingHom [CompleteSpace W] (σ : K →+* W) (z : J → W) :
    absoluteRing σ z →+* W where
  toFun f := eval σ z f.val
  map_zero' := eval_zero
  map_one' := eval_one
  map_add' f g := eval_add f.2 g.2
  map_mul' f g := eval_mul f.2 g.2

theorem absolute_sum {ι : Type*} (s : Finset ι) (f : ι → Puiseux J K)
    (hf : ∀ k ∈ s, Absolute σ z (f k)) : Absolute σ z (∑ k ∈ s, f k) :=
  (absoluteRing σ z).sum_mem hf

theorem eval_sum [CompleteSpace W] {ι : Type*} (s : Finset ι) (f : ι → Puiseux J K)
    (hf : ∀ k ∈ s, Absolute σ z (f k)) :
    eval σ z (∑ k ∈ s, f k) = ∑ k ∈ s, eval σ z (f k) :=
  by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hs ih =>
      have hs' : ∀ k ∈ s, Absolute σ z (f k) :=
        fun _ hk => hf _ (Finset.mem_insert_of_mem hk)
      rw [Finset.sum_insert hs, Finset.sum_insert hs,
        eval_add (hf i (Finset.mem_insert_self ..)) (absolute_sum _ _ hs'), ih hs']

open scoped Kronecker

variable {X Y Z X' Y' : Type*}

def coeffM (M : Matrix X Y (Puiseux J K)) (i : J → ℤ) : Matrix X Y K :=
  M.map (fun f => f.coeff i)

omit [Fintype J] in
@[simp] theorem coeffM_apply (M : Matrix X Y (Puiseux J K)) (i x y) :
    coeffM M i x y = (M x y).coeff i := rfl

def AbsoluteM (σ : K →+* W) (z : J → W) (M : Matrix X Y (Puiseux J K)) : Prop :=
  ∀ x y, Absolute σ z (M x y)

def evalM (σ : K →+* W) (z : J → W) (M : Matrix X Y (Puiseux J K)) : Matrix X Y W :=
  M.map (eval σ z)

@[simp] theorem evalM_apply (M : Matrix X Y (Puiseux J K)) (x y) :
    evalM σ z M x y = eval σ z (M x y) := rfl

@[simp] theorem absoluteM_C (M : Matrix X Y K) : AbsoluteM σ z (M.map C) :=
  fun _ _ => absolute_C _

@[simp] theorem evalM_C (M : Matrix X Y K) :
    evalM σ z (M.map C) = M.map σ :=
  Matrix.ext fun _ _ => eval_C _

@[simp] theorem absoluteM_one [DecidableEq X] :
    AbsoluteM σ z (1 : Matrix X X (Puiseux J K)) := by
  intro x y; rw [Matrix.one_apply]; split <;> simp

@[simp] theorem evalM_one [DecidableEq X] : evalM σ z 1 = (1 : Matrix X X W) := by
  ext x y; simp [Matrix.one_apply, apply_ite (eval _ _)]

theorem AbsoluteM.add {M N : Matrix X Y (Puiseux J K)}
    (h : AbsoluteM σ z M) (k : AbsoluteM σ z N) :
    AbsoluteM σ z (M + N) :=
  fun _ _ => (h _ _).add (k _ _)

theorem evalM_add [CompleteSpace W] {M N : Matrix X Y (Puiseux J K)}
    (h : AbsoluteM σ z M) (k : AbsoluteM σ z N) :
    evalM σ z (M + N) = evalM σ z M + evalM σ z N :=
  Matrix.ext fun _ _ => eval_add (h _ _) (k _ _)

theorem AbsoluteM.mul [Fintype Y] {M : Matrix X Y (Puiseux J K)} {N : Matrix Y Z (Puiseux J K)}
    (h : AbsoluteM σ z M) (k : AbsoluteM σ z N) :
    AbsoluteM σ z (M * N) := by
  intro x y; rw [Matrix.mul_apply]
  exact absolute_sum _ _ (fun _ _ => (h _ _).mul (k _ _))

theorem evalM_mul [CompleteSpace W] [Fintype Y]
    {M : Matrix X Y (Puiseux J K)} {N : Matrix Y Z (Puiseux J K)}
    (h : AbsoluteM σ z M) (k : AbsoluteM σ z N) :
    evalM σ z (M * N) = evalM σ z M * evalM σ z N := by
  ext
  rw [evalM_apply, Matrix.mul_apply, Matrix.mul_apply,
    eval_sum _ _ (fun _ _ => (h _ _).mul (k _ _))]
  exact Finset.sum_congr rfl fun _ _ => eval_mul (h _ _) (k _ _)

theorem AbsoluteM.kron {M : Matrix X Y (Puiseux J K)} {N : Matrix X' Y' (Puiseux J K)}
    (h : AbsoluteM σ z M) (k : AbsoluteM σ z N) :
    AbsoluteM σ z (M ⊗ₖ N) :=
  fun _ _ => (h _ _).mul (k _ _)

theorem evalM_kron [CompleteSpace W] {M : Matrix X Y (Puiseux J K)} {N : Matrix X' Y' (Puiseux J K)}
    (h : AbsoluteM σ z M) (k : AbsoluteM σ z N) :
    evalM σ z (M ⊗ₖ N) = evalM σ z M ⊗ₖ evalM σ z N :=
  Matrix.ext fun _ _ => eval_mul (h _ _) (k _ _)

section

omit [Fintype J]

theorem coeffM_add (M N : Matrix X Y (Puiseux J K)) (a) :
    coeffM (M + N) a = coeffM M a + coeffM N a := rfl

theorem coeffM_C [DecidableEq (J → ℤ)] (M : Matrix X Y K) (a : J → ℤ) :
    coeffM (M.map C) a = if a = 0 then M else 0 := by
  ext; rw [coeffM_apply, Matrix.map_apply]
  change (single 0 _).coeff a = _
  rw [coeff_single]; split <;> rfl

open Filter

theorem eventually_coeffM_mul [Finite X] [Fintype Y] [Finite Z]
    (M : Matrix X Y (Puiseux J K)) (N : Matrix Y Z (Puiseux J K)) (a) :
    ∀ᶠ s : Finset (J → ℤ) in atTop,
      coeffM (M * N) a = ∑ i ∈ s, coeffM M i * coeffM N (a-i) := by
  simp only [← Matrix.ext_iff, coeffM_apply, Matrix.mul_apply, Matrix.sum_apply,
    coeff_sum, eventually_all]
  intro x z
  filter_upwards [eventually_all.mpr (fun y => eventually_conv (M x y) (N y z) a)] with s h
  exact (Finset.sum_congr rfl (fun y _ => (h y).2)).trans Finset.sum_comm

theorem eventually_coeffM_kron [Finite X] [Finite Y] [Finite X'] [Finite Y']
    (M : Matrix X Y (Puiseux J K)) (N : Matrix X' Y' (Puiseux J K)) (a) :
    ∀ᶠ s : Finset (J → ℤ) in atTop,
      coeffM (M ⊗ₖ N) a = ∑ i ∈ s, coeffM M i ⊗ₖ coeffM N (a-i) := by
  simp only [← Matrix.ext_iff, Matrix.sum_apply, eventually_all]
  intro x y
  exact (eventually_conv (M x.1 y.1) (N x.2 y.2) a).mono fun _ h => h.2

end

end Puiseux

end OAI.NumberTheory.Transcendence.VolumeComparison
