module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Null
public import Mathlib.Algebra.DualNumber
import OAI.NumberTheory.Transcendence.Groups.Tangent.Radical
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Filtration

/-!
# Reducedness by lifting tangent vectors

A form of the algebraic key step of Cartier's theorem. Suppose at each closed point of
the spectrum of A, every tangent vector comes from a global vector field. Then in
characteristic zero A is reduced (here A finite type over an algebraically closed field).

We use the Euler vector field argument. Derivations preserve the nilradical N. For the
maximal ideal M of a closed point, take an Euler vector field D, linear combination of
lifts of a tangent basis with coefficients from M. On the nth associated graded of the
M-adic filtration D acts by n, but sends N into MN. Thus N is in every power of M.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Cartier

open TrivSqZeroExt Module Filter
open scoped DualNumber

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

set_option backward.isDefEq.respectTransparency false in
/-- Map both coordinates in dual numbers. -/
def duals (f : A →ₐ[K] B) : A[ε] →ₐ[K] B[ε] where
  toFun x := ⟨f x.fst, f x.snd⟩
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_add' _ _ := TrivSqZeroExt.ext (map_add f _ _) (map_add f _ _)
  map_mul' x y := TrivSqZeroExt.ext (map_mul f _ _) (by
    change f (snd (x*y)) = _
    rw [DualNumber.snd_mul, map_add, map_mul, map_mul, DualNumber.snd_mul]
    rfl)
  commutes' k := TrivSqZeroExt.ext (f.commutes k) (map_zero f)

set_option backward.isDefEq.respectTransparency false in
/-- Every tangent vector at e comes from a vector field. -/
def Liftable (e : A →ₐ[K] K) : Prop :=
  ∀ d : A →ₐ[K] K[ε], (fstHom K K K).comp d = e →
    ∃ D : A →ₐ[K] A[ε], (fstHom K A A).comp D = AlgHom.id K A ∧
      (duals e).comp D = d

variable (e : A →ₐ[K] K)

local notation "m" => RingHom.ker e

set_option backward.isDefEq.respectTransparency false in
/-- A cotangent functional comes from a derivation. -/
private theorem exists_derivation (he : Liftable e) (l : (m).Cotangent →ₗ[K] K) :
    ∃ D : Derivation K A A, ∀ x : m, e (D x) = l ((m).toCotangent x) := by
  let p : A →ₗ[K] m :=
    (LinearMap.id - (Algebra.linearMap K A).comp e.toLinearMap).codRestrict ((m).restrictScalars K)
      (by
        intro x
        change e (x - algebraMap K A (e x)) = 0
        rw [map_sub, e.commutes, Algebra.algebraMap_self_apply, sub_self])
  let q := l.comp (((m).toCotangent.restrictScalars K).comp p)
  have hp (k : K) : p (algebraMap K A k) = 0 := by
    apply Subtype.ext
    change algebraMap K A k - algebraMap K A (e (algebraMap K A k)) = 0
    rw [e.commutes, Algebra.algebraMap_self_apply, sub_self]
  have hq (k : K) : q (algebraMap K A k) = 0 := by
    simp [q, hp]
  have hm (x y : A) : q (x*y) = e x * q y + q x * e y := by
    have h : (m).toCotangent (p (x*y)) =
        (m).toCotangent (e x • p y + e y • p x) := by
      rw [Ideal.toCotangent_eq, pow_two]
      convert Ideal.mul_mem_mul (p x).prop (p y).prop using 1
      change x*y - algebraMap K A (e (x*y)) -
        (e x • (y - algebraMap K A (e y)) + e y • (x - algebraMap K A (e x))) =
        (x - algebraMap K A (e x)) * (y - algebraMap K A (e y))
      rw [map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
      ring
    rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower] at h
    rw [mul_comm (q x)]
    simpa [q] using congrArg l h
  let d : A →ₐ[K] K[ε] := {
    toFun := fun x => ⟨e x, q x⟩
    map_zero' := TrivSqZeroExt.ext (map_zero e) (map_zero q)
    map_one' := TrivSqZeroExt.ext (map_one e) (show q 1 = 0 by simpa using hq 1)
    map_add' _ _ := TrivSqZeroExt.ext (map_add e _ _) (map_add q _ _)
    map_mul' x y := TrivSqZeroExt.ext (map_mul e _ _) (by
      rw [DualNumber.snd_mul]
      exact hm x y)
    commutes' k := TrivSqZeroExt.ext (e.commutes k) (hq k) }
  obtain ⟨g,hg,hg'⟩ := he d rfl
  have hg (x : A) : (g x).fst = x := DFunLike.congr_fun hg x
  let D := Derivation.mk' (((sndHom A A).restrictScalars K).comp g.toLinearMap) (by
    intro x y
    change (g (x*y)).snd = x * (g y).snd + y * (g x).snd
    rw [map_mul, DualNumber.snd_mul, hg, hg, mul_comm _ y])
  refine ⟨D, fun x => ?_⟩
  have h : e (D x) = q x := congrArg snd (DFunLike.congr_fun hg' x.val)
  have hp' : p x = x := by
    apply Subtype.ext
    change x.val - algebraMap K A (e x) = x.val
    rw [RingHom.mem_ker.mp x.prop, map_zero, sub_zero]
  simpa [q, hp'] using h

private theorem euler_all {ι : Type*} {l : Filter ι} {D : ι → Derivation K A A}
    (h1 : ∀ x ∈ m, ∀ᶠ i in l, x - D i x ∈ m ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    ∀ x ∈ m ^ n, ∀ᶠ i in l, n * x - D i x ∈ m ^ (n+1) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using h1
  | succ n hn ih =>
    intro x hx
    rw [pow_succ] at hx
    change x ∈ m^n • m at hx
    refine Submodule.smul_induction_on (R := A) (I := m^n) (N := m)
      (p := fun y => ∀ᶠ i in l, n.succ * y - D i y ∈ m ^ (n+1+1)) hx ?_ ?_
    · intro x hx y hy
      filter_upwards [ih x hx, h1 y hy] with i hxi hyi
      have hx' := Ideal.mul_mem_mul hxi hy
      have hy' := Ideal.mul_mem_mul hx hyi
      rw [← pow_succ] at hx'
      rw [← pow_add] at hy'
      rw [smul_eq_mul, (D i).leibniz, smul_eq_mul, smul_eq_mul, Nat.cast_succ]
      convert (m ^ (n+1+1)).add_mem hx' hy' using 1
      ring
    · intro x y hx hy
      filter_upwards [hx,hy] with i hxi hyi
      rw [map_add, mul_add, add_sub_add_comm]
      exact Ideal.add_mem _ hxi hyi

variable [CharZero K]

theorem nilradical_le_pow (he : Liftable e) (n : ℕ) : nilradical A ≤ m ^ n := by
  classical
  let : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ K)
  let I := Module.Free.ChooseBasisIndex K (m).Cotangent
  let b : Basis I K (m).Cotangent := Module.Free.chooseBasis K _
  choose z hz using fun i => (m).toCotangent_surjective (b i)
  choose d hd using fun i => exists_derivation e he (b.coord i)
  let D (s : Finset I) := ∑ i ∈ s, (z i).val • d i
  have hD (s : Finset I) (x : A) : D s x = ∑ i ∈ s, (z i).val * d i x := by
    unfold D
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]
      rfl

  -- Euler on M/M².
  have h1 : ∀ x ∈ m, ∀ᶠ s in atTop, x - D s x ∈ m ^ 2 := by
    intro x hx
    let v := (m).toCotangent ⟨x,hx⟩
    filter_upwards [eventually_ge_atTop (b.repr v).support] with s hs
    let y : m := ∑ i ∈ s, e (d i x) • z i
    have hcoord (i : I) : e (d i x) = b.repr v i := hd i ⟨x,hx⟩
    have hv : (m).toCotangent y = v := by
      simp only [y, map_sum, LinearMap.map_smul_of_tower, hz, hcoord]
      have := b.linearCombination_repr v
      rwa [Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ hs _ (by simp)] at this
    have hy : x - y.val ∈ m ^ 2 := (m).toCotangent_eq.mp hv.symm
    rw [← sub_add_sub_cancel x y.val (D s x)]
    refine Ideal.add_mem _ hy ?_
    change (m).subtype y - D s x ∈ m ^ 2
    rw [hD, pow_two]
    unfold y
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    change e (d i x) • (z i).val - (z i).val * d i x ∈ _
    rw [Algebra.smul_def, mul_comm _ (z i).val, ← mul_sub]
    refine Ideal.mul_mem_mul (z i).prop ?_
    rw [RingHom.mem_ker, map_sub, e.commutes, Algebra.algebraMap_self_apply, sub_self]

  rcases n with _|n
  · simp
  induction n with
  | zero =>
    rw [pow_one]
    intro x hx
    exact ((mem_nilradical.mp hx).map e).eq_zero
  | succ n ih =>
    intro x hx
    obtain ⟨s,hs⟩ := (euler_all e h1 (Nat.succ_pos n) x (ih hx)).exists
    have hDx : D s x ∈ m ^ (n+1+1) := by
      rw [hD, pow_succ']
      refine Submodule.sum_mem _ (fun i _ => Ideal.mul_mem_mul (z i).prop ?_)
      exact ih ((d i).mapsTo_nilradical hx)
    have hnx := Ideal.add_mem _ hs hDx
    rw [sub_add_cancel] at hnx
    have hu := (isUnit_iff_ne_zero.mpr
      (Nat.cast_ne_zero (R := K) |>.mpr (Nat.succ_ne_zero n))).map (algebraMap K A)
    rw [map_natCast] at hu
    obtain ⟨u,hu⟩ := hu
    rw [← hu] at hnx
    simpa using Ideal.mul_mem_left _ (u⁻¹).val hnx

theorem reduced [IsAlgClosed K] [Algebra.FiniteType K A]
    (h : ∀ e : A →ₐ[K] K, Liftable e) : IsReduced A := by
  have := Algebra.FiniteType.isNoetherianRing K A
  constructor
  intro x hx
  by_contra hne
  let J : Ideal A := LinearMap.ker (LinearMap.mulRight A x)
  have hJ : J ≠ ⊤ := by
    intro htop
    have : 1 ∈ J := htop.symm ▸ Submodule.mem_top
    exact hne (by simpa using (show 1 * x = 0 from this))
  obtain ⟨M,hM,hJM⟩ := J.exists_le_maximal hJ
  obtain ⟨e,rfl⟩ := exists_algHom_ker K K hM
  obtain ⟨r,hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (RingHom.ker e) x).mp (by
    rw [Submodule.mem_iInf]
    intro n
    rw [smul_eq_mul, ← Ideal.one_eq_top, mul_one]
    exact nilradical_le_pow e (h e) n (mem_nilradical.mpr hx))
  have hr1 : r.val - 1 ∈ J := by
    change (r.val - 1) • x = 0
    rw [sub_smul, hr, one_smul, sub_self]
  apply hM.ne_top
  rw [Ideal.eq_top_iff_one]
  simpa using (RingHom.ker e).sub_mem r.prop (hJM hr1)

end OAI.NumberTheory.Transcendence.Groups.Cartier
