module

public import OAI.NumberTheory.Langlands.AG.ValEnv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import OAI.NumberTheory.Langlands.VClosed.VClosed
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Tactic.Linarith

/-!
# Approximation for a finite system of polynomial equations

Paper 4 (force:approx). Ultraproduct solution to the finite-test problem.
Rescaling depths (or equivalently the valuation), the target accuracy
is fixed and node accuracy tends to infinity. Recover exact solutions
from the coefficient field for a coarsening. It works with varying
valued fields, and without completeness.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.ApproxArc

open CategoryTheory AG

variable {k : Type} [Field k]

@[expose] public def Deep (A : ValEnv k) (d : ℝ) (x : A.K) : Prop :=
  x = 0 ∨ d ≤ A.val x

section
variable {A : ValEnv k} {d e : ℝ} {x y : A.K}

public lemma Deep.mono (h : Deep A d x) (he : e ≤ d) : Deep A e x :=
  h.imp id (le_trans he)

public lemma Deep.ord (h : Deep A d x) (hx : x ≠ 0) : d ≤ A.val x :=
  h.resolve_left hx

public lemma deep_mem (x : A.K) : Deep A 0 x ↔ ∃ a, A.ι a = x := by
  rcases eq_or_ne x 0 with rfl|hx
  · exact iff_of_true (.inl rfl) ⟨0,A.ι.hom.map_zero⟩
  · rw [Deep, or_iff_right hx, A.mem hx]

public lemma deep_int (a : A.R) : Deep A 0 (A.ι a) := (deep_mem _).mpr ⟨_,rfl⟩
public lemma Deep.mul (h : Deep A d x) (hh : Deep A e y) : Deep A (d + e) (x * y) := by
  rcases eq_or_ne (x * y) 0 with z|nz
  · exact .inl z
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp nz
  right
  rw [A.val_mul hx hy]
  exact add_le_add (h.ord hx) (hh.ord hy)

public lemma Deep.mul_right (h : Deep A d x) (hh : Deep A 0 y) : Deep A d (x * y) := by
  simpa using h.mul hh

public lemma Deep.neg (h : Deep A d x) : Deep A d (-x) := by
  rw [← mul_neg_one]
  exact h.mul_right ((deep_mem _).mpr ⟨-1,by change A.ι.hom _ = _; rw [map_neg,map_one]⟩)

public lemma Deep.add (h : Deep A d x) (hh : Deep A d y) : Deep A d (x + y) := by
  have aux (x y : A.K) (hx : x ≠ 0) (hy : y ≠ 0) (h : Deep A d x) (e : A.val x ≤ A.val y) :
      Deep A d (x + y) := by
    have : Deep A 0 (x⁻¹ * y) := .inr (by
      rw [A.val_mul (inv_ne_zero hx) hy, A.val_inv hx]; linarith)
    rw [show x + y = x * (1 + x⁻¹ * y) by rw [mul_add,mul_one,mul_inv_cancel_left₀ hx]]
    obtain ⟨a,ha⟩ := (deep_mem _).mp this
    exact h.mul_right ((deep_mem _).mpr ⟨1 + a,by rw [← ha]; change A.ι.hom _ = _; rw [map_add,map_one]⟩)
  rcases eq_or_ne x 0 with rfl|hx
  · simpa
  rcases eq_or_ne y 0 with rfl|hy
  · simpa
  rcases le_total (A.val x) (A.val y) with e|e
  · exact aux x y hx hy h e
  · rw [add_comm]
    exact aux y x hy hx hh e

end

open Filter

variable (A : ℕ → ValEnv k)

abbrev ProdK := ∀ i, (A i).K

def getK (i) : ProdK A →ₐ[k] (A i).K where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

abbrev U : Filter ℕ := hyperfilter ℕ

theorem field :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (f : ProdK A →ₐ[k] K),
      Function.Surjective f ∧ ∀ x y, f x = f y ↔ ∀ᶠ i in U, x i = y i := by
  let I : Ideal (ProdK A) := {
    carrier := {x | ∀ᶠ i in U, x i = 0}
    zero_mem' := Eventually.of_forall (fun _ => rfl)
    add_mem' := fun hx hy => Eventually.mp (Eventually.and hx hy)
      (Eventually.of_forall (fun _ ⟨x,y⟩ => add_eq_zero_iff_eq_neg.mpr (by rw [x,y,neg_zero])))
    smul_mem' := fun _ _ hx => Eventually.mono hx (fun _ h => mul_eq_zero_of_right _ h) }
  have : I.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => ?_,?_⟩
    · obtain ⟨_,h⟩ := Eventually.exists h
      exact one_ne_zero h
    intro J x le hx xJ
    have ev : ∀ᶠ i in U, x i ≠ 0 := Ultrafilter.eventually_not.mpr hx
    have e : 1 - x⁻¹ * x ∈ I := ev.mono fun i hi =>
      sub_eq_zero.mpr (inv_mul_cancel₀ hi).symm
    exact (Submodule.sub_mem_iff_left J (J.mul_mem_left _ xJ)).mp (le e)
  refine ⟨_ , Ideal.Quotient.field I, inferInstance, Ideal.Quotient.mkₐ k I,
    Ideal.Quotient.mk_surjective, fun x y => ?_⟩
  refine Ideal.Quotient.eq.trans ((eventually_congr (Eventually.of_forall fun i =>
    sub_eq_zero)))

structure Lens {K : Type} [Field K] [Algebra k K]
    (f : ProdK A →ₐ[k] K) (d : ℕ → ℝ) : Prop where
  surj : Function.Surjective f
  eq (x y) : f x = f y ↔ ∀ᶠ i in U, x i = y i
  pos i : 0 < d i

namespace Lens
variable {A} {K : Type} [Field K] [Algebra k K] {f : ProdK A →ₐ[k] K}
  {d : ℕ → ℝ} (l : Lens A f d)

include l
open Polynomial in
lemma algClosed (h : ∀ i, IsAlgClosed (A i).K) : IsAlgClosed K := by
  apply IsAlgClosed.of_exists_root
  intro p hp hd
  obtain ⟨q,rfl,he,hq⟩ := lifts_and_degree_eq_and_monic
    (map_surjective f.toRingHom l.surj p) hp
  have pick (i) : ∃ x, (q.map (getK A i).toRingHom).eval x = 0 :=
    IsAlgClosed.exists_root _ (by rw [hq.degree_map, he]; exact hd.degree_pos.ne')
  choose x hx using pick
  have e : q.eval x = 0 := funext fun i =>
    (eval_map_apply (getK A i).toRingHom x).symm.trans (hx i)
  exact ⟨f.toRingHom x,by rw [eval_map_apply,e,map_zero]⟩
omit l in
lemma constant_deep (x : k) (i) :
    Deep (A i) 0 (algebraMap k (A i).K x) := by
  rw [IsScalarTower.algebraMap_apply k (A i).R (A i).K]
  exact deep_int _

def moderate : Subalgebra k K where
  carrier := {x | ∃ y : ProdK A, f y = x ∧ ∃ c : ℝ, ∀ᶠ i in U, Deep (A i) (c * d i) (y i)}
  algebraMap_mem' x := ⟨_,f.commutes x,0,Eventually.of_forall fun i => by
    rw [zero_mul]; exact constant_deep x i⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl,c,h⟩ ⟨y,rfl,b,g⟩
    exact ⟨_,map_mul f x y,c+b,(h.and g).mono fun i z => by
      rw [add_mul]; exact z.1.mul z.2⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl,c,h⟩ ⟨y,rfl,b,g⟩
    refine ⟨_,map_add f x y,min c b,(h.and g).mono fun i z => ?_⟩
    exact (z.1.mono (mul_le_mul_of_nonneg_right (min_le_left ..) (l.pos i).le)).add
      (z.2.mono (mul_le_mul_of_nonneg_right (min_le_right ..) (l.pos i).le))

lemma basic (y : ProdK A) (h : ∀ᶠ i in U, Deep (A i) 0 (y i)) : f y ∈ l.moderate :=
  ⟨y,rfl,0,by simpa using h⟩
lemma invert (y : ProdK A) {c} (h : ¬ ∀ᶠ i in U, Deep (A i) (c * d i) (y i)) :
    ∃ z : l.moderate, f y * z.val = 1 := by
  have e : ∀ᶠ i in U, y i ≠ 0 ∧ (A i).val (y i) < c * d i :=
    (Ultrafilter.eventually_not.mpr h).mono fun _ hh =>
      ⟨mt Or.inl hh,lt_of_not_ge (mt Or.inr hh)⟩
  have m : f (y⁻¹) ∈ l.moderate := by
    refine ⟨_,rfl,-c,e.mono fun i hh => Or.inr ?_⟩
    rw [Pi.inv_apply,(A i).val_inv hh.1,neg_mul]
    exact neg_le_neg hh.2.le
  refine ⟨⟨_,m⟩,show f y * f (y⁻¹) = _ from ?_⟩
  rw [← map_mul, ← map_one f, l.eq]
  exact e.mono fun _ h => mul_inv_cancel₀ h.1

lemma closed (h : ∀ i, IsAlgClosed (A i).K) : VClosed l.moderate := by
  have int (x : K) : IsLocalization.IsInteger l.moderate x ∨
      IsLocalization.IsInteger l.moderate x⁻¹ := by
    obtain ⟨y,rfl⟩ := l.surj x
    by_cases e : ∀ᶠ i in U, Deep (A i) (0 * d i) (y i)
    · exact .inl ⟨⟨_,l.basic y (by simpa using e)⟩,rfl⟩
    obtain ⟨z,hz⟩ := l.invert y e
    exact .inr ⟨z,(inv_eq_of_mul_eq_one_right hz).symm⟩
  have : IsFractionRing l.moderate K :=
    isFractionRing_of_exists_eq_algebraMap_or_inv_eq_algebraMap_of_injective (fun x => by
      rcases int x with ⟨a,h⟩|⟨a,h⟩
      · exact ⟨a,.inl h.symm⟩
      · exact ⟨a,.inr h.symm⟩) Subtype.val_injective
  have : ValuationRing l.moderate :=
    (ValuationRing.iff_isInteger_or_isInteger ..).mpr int
  have := l.algClosed h
  exact VClosed.of_frac K

lemma small {x : l.moderate} (y : ProdK A) (ey : f y = x.val) :
    ¬ IsUnit x ↔ ∀ c, ∀ᶠ i in U, Deep (A i) (c * d i) (y i) := by
  constructor
  · intro h c
    by_contra ne
    obtain ⟨z,e⟩ := l.invert y ne
    rw [ey] at e
    exact h (IsUnit.of_mul_eq_one z (Subtype.ext e))
  · rintro h u
    obtain ⟨z,hz,c,ev⟩ := (↑(u.unit⁻¹) : l.moderate).property
    have e : f (y * z) = f 1 := by
      rw [map_mul,ey,hz,map_one]
      exact congrArg Subtype.val u.unit.mul_inv
    obtain ⟨i,⟨hi,hj⟩,he⟩ := (((h (1-c)).and ev).and ((l.eq ..).mp e)).exists
    have bad := hi.mul hj
    change y i * z i = 1 at he
    rw [he] at bad
    replace bad := bad.ord one_ne_zero
    rw [(A i).val_one] at bad
    linarith [l.pos i]

open IsLocalRing in
lemma desc (h : ∀ i, IsAlgClosed (A i).K) :
    ∃ e : l.moderate →ₐ[k] l.moderate,
      (∀ x, ¬ IsUnit (e x - x)) ∧ (∀ x, ¬ IsUnit x → e x = 0) := by
  have := (l.closed h).isLocal
  let r := IsScalarTower.toAlgHom k l.moderate (ResidueField l.moderate)
  have : IsLocalHom r := by
    exact ⟨fun a => isUnit_of_map_unit (residue _) a⟩
  obtain ⟨g,hg⟩ := (l.closed h).residue_section r residue_surjective
  have eq x : r x = 0 ↔ ¬ IsUnit x := residue_eq_zero_iff x
  exact ⟨g.comp r,fun x => (eq _).mp (by rw [AlgHom.comp_apply,map_sub,hg,sub_self]),
    fun x hx => by rw [AlgHom.comp_apply,(eq _).mpr hx,map_zero]⟩

variable {T : Type}
open MvPolynomial

lemma eval (u : T → l.moderate) (v : T → ProdK A)
    (hv : ∀ t, f (v t) = (u t).val)
    (p : MvPolynomial T k) :
    f (aeval v p) = (aeval u p).val := by
  rw [comp_aeval_apply]
  change _ = l.moderate.val _
  rw [comp_aeval_apply]
  simp only [hv]; rfl

lemma zero [Finite T] (alg : ∀ i, IsAlgClosed (A i).K)
    (s : Set (MvPolynomial T k)) (fin : s.Finite)
    (x : ∀ i, T → (A i).R)
    (h : ∀ i p, p ∈ s → Deep (A i) (((i : ℝ) + 1) * d i) ((A i).ι (aeval (x i) p))) :
    ∃ i, ∃ y : T → (A i).R,
      (∀ p ∈ s, aeval y p = 0) ∧ ∀ t, Deep (A i) (d i) ((A i).ι (y t - x i t)) := by
  let v : T → ProdK A := fun t i => (A i).ι (x i t)
  let u : T → l.moderate := fun t => ⟨_,l.basic (v t) (Eventually.of_forall fun _ => deep_int _)⟩
  obtain ⟨e,sub,zero⟩ := l.desc alg
  let u' : T → l.moderate := fun t => e (u t)
  choose w hw using fun t => l.surj (u' t).val
  have near : ∀ᶠ i in U, ∀ t, Deep (A i) (d i) (w t i - v t i) := by
    refine eventually_all.mpr fun t => ?_
    have st : ¬ IsUnit (u' t - u t) := sub _
    have eq : f (w t - v t) = (u' t - u t).val := by rw [map_sub,hw]; rfl
    simpa using (l.small _ eq).mp st 1
  have van : ∀ᶠ i in U, ∀ p : s, (aeval w p.val) i = 0 := by
    have := fin.fintype
    refine eventually_all.mpr ?_
    rintro ⟨p,hp⟩
    have z : ¬ IsUnit (aeval u p) := by
      apply (l.small _ (l.eval u v (fun _ => rfl) p)).mpr
      intro c
      obtain ⟨n,hn⟩ := exists_nat_gt c
      have ev : ∀ᶠ i in U, n ≤ i := hyperfilter_le_cofinite (by
        rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop n)
      refine ev.mono fun i hi => ?_
      have cn := hn.le.trans (Nat.cast_le.mpr hi)
      have evi : (aeval v p) i = (A i).ι.hom (aeval (x i) p) := by
        change getK A i (aeval v p) = _
        rw [comp_aeval_apply,comp_aeval_apply]; rfl
      rw [evi]
      exact (h i p hp).mono (mul_le_mul_of_nonneg_right (by linarith) (l.pos i).le)
    have zv := zero _ z
    rw [comp_aeval_apply] at zv
    apply (l.eq (aeval w p) 0).mp
    change aeval u' p = _ at zv
    rw [l.eval u' w hw,zv,map_zero]; rfl
  obtain ⟨i,ni,vi⟩ := (near.and van).exists
  have integ (t) : Deep (A i) 0 (w t i) := by
    rw [← sub_add_cancel (w t i) (v t i)]
    exact ((ni t).mono (l.pos i).le).add (deep_int _)
  choose y hy using fun t => (deep_mem _).mp (integ t)
  change ∀ t, (A i).ι.hom (y t) = w t i at hy
  refine ⟨i,y,fun p hp => ?_, fun t => ?_⟩
  · have z : getK A i (aeval w p) = 0 := vi ⟨p,hp⟩
    rw [comp_aeval_apply] at z
    apply (A i).ι_eq_zero.mp
    change (A i).ι.hom _ = _
    rw [comp_aeval_apply]
    simp only [hy]
    exact z
  · change Deep _ _ ((A i).ι.hom _)
    rw [map_sub,hy]
    exact ni t

end Lens
open MvPolynomial in
public theorem polynomial {T : Type} [Finite T] {s : Set (MvPolynomial T k)} (fin : s.Finite) :
    ∃ D : ℝ, 0 < D ∧ ∀ B : ValEnv k, IsAlgClosed B.K → ∀ d : ℝ, 0 < d →
      ∀ x : T → B.R, (∀ p ∈ s, Deep B (D * d) (B.ι (aeval x p))) →
      ∃ y : T → B.R, (∀ p ∈ s, aeval y p = 0) ∧ ∀ t, Deep B d (B.ι (y t - x t)) := by
  by_contra! bad
  choose A alg d pos x h hy using fun i : ℕ => bad (i + 1) (by linarith)
  obtain ⟨K,hK,kK,f,surj,eq⟩ := field A
  have l : Lens A f d := ⟨surj,eq,pos⟩
  obtain ⟨i,y,hz,hn⟩ := l.zero alg s fin x h
  obtain ⟨t,nt⟩ := hy i y hz
  exact nt (hn t)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.ApproxArc
