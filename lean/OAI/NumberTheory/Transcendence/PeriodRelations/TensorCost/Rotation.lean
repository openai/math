module

public import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Profiles
public import OAI.NumberTheory.Transcendence.Tensor.Robust.Twirl
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.LinearAlgebra.Lagrange

/-!
# Integer twirl

Variant of Tensor.Robust.Twirl. The group exponent M is fixed.
We still mask by a random character, but to keep the result integral
apply an integer-part projection to the mask. Use cyclotomic
interpolation: there is such a projection given by fixed weights on a
set of powers prime to M, so all terms are masks with the original
distribution.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

open Tensor.Robust
open scoped BigOperators

structure Spin (M : ℕ) where
  J : Type
  [fin : Fintype J]
  k : J → ℕ
  cop (j) : M.Coprime (k j)
  w : J → ℂ
  unit : ∑ j, w j = 1
  int {z : ℂ} : z ^ M = 1 → ∃ a : ℤ, ∑ j, w j * z^(k j) = (a : ℂ)

attribute [instance] Spin.fin

namespace Spin

section

open Polynomial Lagrange

lemma exists_spin (M : ℕ) (h : 0 < M) : Nonempty (Spin M) := by
  have : NeZero M := ⟨h.ne'⟩
  let J := ↥(primitiveRoots M ℂ)
  obtain ⟨ζ, hz⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ M := ⟨_, Complex.isPrimitiveRoot_exp M h.ne'⟩
  have : Nonempty J := ⟨⟨_, (mem_primitiveRoots h).mpr hz⟩⟩
  let nodes : J → ℂ := Subtype.val
  have hin : Set.InjOn nodes ↑(Finset.univ (α := J)) := Subtype.val_injective.injOn
  have hn (j) : IsPrimitiveRoot (nodes j) M := (mem_primitiveRoots h).mp j.property
  choose k _ hk he using fun j => hz.isPrimitiveRoot_iff.mp (hn j)
  refine ⟨⟨J, k, fun j => (hk j).symm, fun j => eval 0 (Lagrange.basis Finset.univ nodes j),
    ?_, ?_⟩⟩
  · simpa [interpolate_apply, eval_finsetSum] using
      congrArg (eval 0) (interpolate_one hin Finset.univ_nonempty)
  intro z hz'
  obtain ⟨a, _, rfl⟩ := hz.eq_pow_of_pow_eq_one hz'
  let p := X^a %ₘ cyclotomic M ℤ
  let φ := Int.castRingHom ℂ
  have deg : degree (p.map φ) < (Finset.univ (α := J)).card := by
    rw [Finset.card_univ, Fintype.card_coe, hz.card_primitiveRoots,
      ← degree_cyclotomic M ℤ]
    exact degree_map_le.trans_lt (degree_modByMonic_lt _ (cyclotomic.monic ..))
  have eq : p.map φ = interpolate Finset.univ nodes (fun j => (ζ^a)^(k j)) := by
    refine eq_interpolate_of_eval_eq _ hin deg (fun j _ => ?_)
    have root : (cyclotomic M ℂ).eval (nodes j) = 0 := (hn j).isRoot_cyclotomic h
    have hs := congrArg (fun q => eval (nodes j) (map φ q))
      (modByMonic_add_div (X^a) (cyclotomic M ℤ))
    simp only [Polynomial.map_add, Polynomial.map_mul, map_cyclotomic, eval_add,
      eval_mul, root, zero_mul, add_zero, Polynomial.map_pow, map_X, eval_pow, eval_X] at hs
    rw [← pow_mul, mul_comm, pow_mul, he]
    exact hs
  refine ⟨p.eval 0, ?_⟩
  change _ = φ (p.eval 0)
  rw [← eval_map_apply, map_zero, eq, interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [eval_mul, eval_C, mul_comm]

end

variable {X : Type} [AddCommGroup X] {L : Layout Plane X}

structure Shift (L : Layout Plane X) : Prop where
  translate (a : X) : L.Local L (· + a)

namespace Shift
-- Next three lemmas directly from Tensor/Robust/Twirl,
-- removing an extra assumption of exponent two.

theorem rel_add (h : Shift L) {p : Plane} {x y z w}
    (ha : L.rel p x y) (hb : L.rel p z w) :
    L.rel p (x + z) (y + w) := by
  apply L.trans (h.translate z _ ha)
  beta_reduce
  rw [add_comm y z, add_comm y w]
  exact h.translate y _ hb

theorem rel_sum (h : Shift L) {p : Plane} {I : Type}
    {s : Finset I} {f g : I → X} (he : ∀ i, L.rel p (f i) (g i)) :
    L.rel p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.rel_add (he i) ih

/-- Every character splits as a product over sites. -/
theorem pure [Finite X] (h : Shift L) (χ : AddChar X ℂ) :
    L.Pure (χ : X → ℂ) := by
  let sites := L.finite_supp.toFinset
  -- projection onto the coordinate at site q
  choose proj hproj using fun (q : Plane) x =>
    L.glue 0 (fun p => if q = p then x else 0)
  refine ⟨sites, 1, fun q x => χ (proj q x), ?_, ?_⟩
  · intro q x y e
    apply congrArg χ
    refine L.separate fun p => L.trans (hproj q x p)
      (L.trans ?_ (L.symm (hproj q y p)))
    split
    · subst p; exact e
    · rfl
  · intro x
    have esum : ∑ q ∈ sites, proj q x = x := by
      refine L.separate fun p => ?_
      by_cases hp : p ∈ L.supp
      · have hp' : p ∈ sites := by simpa [sites]
        simpa [hp'] using h.rel_sum (s := sites) (fun q => hproj q x p)
      · exact L.rel_of_notMem hp _ _
    rw [one_mul]
    apply (congrArg χ esum.symm).trans
    exact (congrArg χ.toMonoidHom (ofAdd_sum sites (proj · x))).trans (map_prod ..)

end Shift

open Twirl

variable {M : ℕ} (r : Spin M) {H : AddSubgroup X}

def rotate (j : r.J) (s : Seed H) : Seed H := (s.1, s.2^(r.k j))

def mix (s : Seed H) := ∑ j, r.w j • run H (r.rotate j s)

lemma mix_apply (s : Seed H) (t : X → ℂ) :
    r.mix s t = ∑ j, r.w j • run H (r.rotate j s) t := by simp [mix]

lemma mix_ind (s : Seed H) :
    r.mix s (fun x => ind (x ∈ H)) = (fun x => ind (x ∈ H)) := by
  simp_rw [mix_apply, run_ind, ← Finset.sum_smul, r.unit, one_smul]

lemma order (hm : ∀ x : X, M • x = 0)
    (χ : AddChar (X ⧸ H) ℂ) (x : X ⧸ H) : (χ x)^M = 1 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H x
  rw [← χ.map_nsmul_eq_pow, ← map_nsmul, hm, map_zero, χ.map_zero_eq_one]

lemma mix_div (hm : ∀ x : X, M • x = 0) (s : Seed H) {t : X → ℂ} {d : ℤ}
    (ht : ∀ x, DivBy (t x) d) (x) : DivBy (r.mix s t x) d := by
  obtain ⟨a, ha⟩ := r.int (order hm s.2 x)
  have e : r.mix s t x = t (x + s.1.val) * (a : ℂ) := by
    rw [mix_apply, Finset.sum_apply, ← ha, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [rotate, run_apply, AddChar.pow_apply, mul_left_comm (r.w j)]
  rw [e, ← add_zero d]
  exact (ht _).mul ⟨a, by simp⟩

variable [Fintype X]

lemma rotate_bij (hm : ∀ x : X, M • x = 0) (j : r.J) :
    Function.Bijective (r.rotate (H := H) j) := by
  apply Finite.injective_iff_bijective.mp
  intro s t he
  have h : s.2 ^ r.k j = t.2 ^ r.k j := congrArg Prod.snd he
  have hg : (s.2 / t.2) ^ M.gcd (r.k j) = 1 := by
    rw [pow_gcd_eq_one]
    constructor
    · ext x
      rw [AddChar.pow_apply, order hm]; rfl
    · rw [div_pow, h, div_self']
  rw [(r.cop j).gcd_eq_one, pow_one, div_eq_one] at hg
  have e := congrArg Prod.fst he
  exact Prod.ext e hg

lemma cost_mix (s : Seed H) {S : Finset Plane} {p : Profile} (hl : L.supp ⊆ S)
    (hl' : Shift L) {t : X → ℂ} {c : ℝ} (ht : Cost p L t c) :
    Cost p L (r.mix s t) (c + p.overhead S * bits r.J) := by
  rw [mix_apply]
  exact Cost.sum hl fun j => ((ht.pull (hl'.translate _)).mul_pure (hl'.pure _)).smul _

def amp := ∑ j, ‖r.w j‖

lemma amp_nonneg : 0 ≤ r.amp := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

lemma mix_bound (hm : ∀ x : X, M • x = 0)
    (t : X → ℂ) {b : ℝ} (hb : 0 ≤ b) (ht : energy t ≤ b^2 * Fintype.card H) (a : Finset X)
    (ha : ∀ x ∈ a, ∀ y ∈ a, x - y ∈ H → x = y) :
    𝔼 s : Seed H, ‖∑ x ∈ a, r.mix s t x‖ ≤ r.amp * b := by
  let f (s : Seed H) := ∑ x ∈ a, run H s t x
  have he : 𝔼 s, ‖f s‖ ≤ b := by
    refine le_of_sq_le_sq ?_ hb
    have h : (𝔼 s, ‖f s‖)^2 ≤ 𝔼 s, ‖f s‖^2 := by
      simpa using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun s => ‖f s‖) (fun _ => 1)
    exact h.trans ((expect_sq_sum_le H t a ha).trans
      ((div_le_iff₀ (by positivity)).mpr ht))
  have hp (s : Seed H) : ‖∑ x ∈ a, r.mix s t x‖ ≤
      ∑ j, ‖r.w j‖ * ‖f (r.rotate j s)‖ := by
    simp only [mix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_mul ..).le)
  refine (Finset.expect_le_expect (fun s _ => hp s)).trans ?_
  rw [Finset.expect_sum_comm, amp, Finset.sum_mul]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← Finset.mul_expect]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (Fintype.expect_bijective _ (r.rotate_bij hm j) _ _ (fun _ => rfl)).trans_le he

/-- Given a target (support subgroup), a separating kernel and an error,
we can map through the kernel with a chosen integer mask. This keeps the
target's output unchanged and controls the image of the error. -/
lemma transfer {Y : Type} [Fintype Y] [Nonempty Y] (N : Layout Plane Y)
    (hm : ∀ x : X, M • x = 0)
    {t : X → ℂ} (ht : t = fun x => ind (x ∈ H))
    {S : Finset Plane} (hL : L.supp ⊆ S) (hl : Shift L)
    (k : X × Y → ℂ) (hk : ∀ x, k x = 0 ∨ k x = 1)
    (sep : ∀ x x' y, k (x, y) ≠ 0 → k (x', y) ≠ 0 → x - x' ∈ H → x = x')
    (e : X → ℂ) {b : ℝ} (hb : 0 ≤ b) (he : energy e ≤ b^2 * energy t) :
    ∃ f : (X → ℂ) →ₗ[ℂ] (Y → ℂ),
      (∀ y, f t y = ∑ x, t x * k (x, y)) ∧
      (∀ z d, (∀ x, DivBy (z x) d) → ∀ y, DivBy (f z y) d) ∧
      (∀ p z c d, Cost p L z c → Cost p (L.prod N) k d →
        Cost p N (f z) (c + p.overhead S * bits r.J + d)) ∧
      ∑ y, ‖f e y‖ ≤ Fintype.card Y * (r.amp * b) := by
  let f (s : Seed H) : (X → ℂ) →ₗ[ℂ] (Y → ℂ) :=
    { toFun := fun z y => ∑ x, r.mix s z x * k (x, y)
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_assoc, Finset.mul_sum] }
  rw [ht, energy_ind] at he
  have hy (y) : 𝔼 s : Seed H, ‖f s e y‖ ≤ r.amp * b := by
    let a := Finset.univ.filter (fun x => k (x, y) ≠ 0)
    have eq (s : Seed H) : f s e y = ∑ x ∈ a, r.mix s e x := by
      unfold a
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases hk (x, y) with g|g <;> simp [g]
    simp_rw [eq]
    exact r.mix_bound hm _ hb he _ (fun _ hx _ hx' => sep _ _ _
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2)
  have exp : 𝔼 s : Seed H, ∑ y, ‖f s e y‖ ≤ Fintype.card Y * (r.amp * b) := by
    rw [Finset.expect_sum_comm]
    exact (Finset.sum_le_sum (fun y _ => hy y)).trans (by simp)
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty exp
  refine ⟨f s, ?_, ?_, fun _ _ _ _ hx hk => (r.cost_mix s hL hl hx).act hk, hs⟩
  · intro y
    simp [ht, f, r.mix_ind]
  · intro z d h y
    change DivBy (∑ x, r.mix s z x * k (x, y)) d
    refine DivBy.sum (fun x _ => ?_)
    rcases hk (x, y) with g|g
    · rw [g, mul_zero]; exact DivBy.zero _
    · rw [g, mul_one]; exact r.mix_div hm _ h x

end Spin

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost
