module

public import OAI.NumberTheory.Transcendence.Deep.Et.Hensel
public import Mathlib.Algebra.DualNumber
public import OAI.NumberTheory.Transcendence.Deep.RZ.Place
import OAI.NumberTheory.Transcendence.Deep.PBC.AIC
import Mathlib.RingTheory.Valuation.LocalSubring
/-!
# Hensel lifting via tangent vectors

For a henselian local ring `R` we give a form of multivariate Hensel's lemma
(for square systems) where the equations are given functorially, and the
Jacobian hypothesis too is presented as a condition on solutions: a given
solution modulo the maximal ideal lifts provided it admits no nontrivial
tangent vector (tested at some field over the residue field). We also give a
specialization for places of algebraically closed fields.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open scoped DualNumber

namespace Hensel

open MvPolynomial

set_option backward.isDefEq.respectTransparency false in
lemma dual_taylor {R k I : Type*} [CommRing R] [CommRing k] [Fintype I] (f : R →+* k)
    (p : MvPolynomial I R) (x v : I → k) :
    eval₂Hom ((algebraMap k k[ε]).comp f) (fun i => (x i, v i)) p =
      (eval₂Hom f x p, ∑ i, eval₂Hom f x (pderiv i p) * v i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C => simp; rfl
  | add p q hp hq =>
    simp only [map_add,hp,hq,add_mul,Finset.sum_add_distrib]
    rfl
  | mul_X p i hp =>
    rw [map_mul, hp]
    ext <;> simp [pderiv_X, Pi.single_apply, apply_ite, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    exact mul_comm _ _

universe u

/-- Lifting for a functorial square system via testing that a point has
no nonzero tangent vector. -/
theorem exists_lift_of_dual
    {R k I : Type u} [CommRing R] [HenselianLocalRing R] [Field k] [Finite I]
    {J : Type*} [Finite J] (card : Nat.card I = Nat.card J)
    (red : R →+* k) [IsLocalHom red]
    (sys : ∀ {S : Type u} [CommRing S], (R →+* S) → (I → S) → (J → S))
    (nat : ∀ {S T : Type u} [CommRing S] [CommRing T] (i : R →+* S)
      (f : S →+* T) (x : I → S) (j : J), f (sys i x j) = sys (f.comp i) (f ∘ x) j)
    (b : I → R)
    (hb : ∀ j, sys red (red ∘ b) j = 0)
    (tangent : ∀ y : I → k[ε], (∀ i, (y i).fst = red (b i)) →
      (∀ j, sys ((algebraMap k k[ε]).comp red) y j = 0) →
      ∀ i, (y i).snd = 0) :
    ∃ a : I → R, (∀ j, sys (.id _) a j = 0) ∧ ∀ i, red (a i) = red (b i) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨e⟩ := Finite.card_eq.mp card
  let p (i : I) : MvPolynomial I R := sys C X (e i)
  have hp {S : Type u} [CommRing S] (f : R →+* S) (x : I → S) (i : I) :
      eval₂Hom f x (p i) = sys f x (e i) := by
    have hc : (eval₂Hom f x).comp C = f := by ext; simp
    have hx : eval₂Hom f x ∘ X = x := by ext; simp
    unfold p
    rw [nat, hc, hx]
  have hm (r : R) : r ∈ IsLocalRing.maximalIdeal R ↔ red r = 0 := by
    rw [← not_iff_not, IsLocalRing.notMem_maximalIdeal, ← isUnit_map_iff red, isUnit_iff_ne_zero]
  have hc : red.comp (eval b) = eval₂Hom red (red ∘ b) := by ext; simp; simp
  have hr (q : MvPolynomial I R) : red (eval b q) = eval₂Hom red (red ∘ b) q :=
    DFunLike.congr_fun hc q
  have hb' (i : I) : eval b (p i) ∈ IsLocalRing.maximalIdeal R := by rw [hm, hr, hp, hb]
  have hj : IsUnit (Matrix.of fun i j => eval b (pderiv j (p i))).det := by
    rw [← isUnit_map_iff red, red.map_det, isUnit_iff_ne_zero]
    intro h
    obtain ⟨v,hv,hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    refine hv (funext (tangent (fun i => ((red ∘ b) i, v i)) (fun _ => rfl) ?_))
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    erw [← hp, dual_taylor, hp, hb]
    simp only [← hr]
    exact Prod.ext rfl (congrFun hv' i)
  obtain ⟨a,ha,hred⟩ := exists_mv_root p b hb' hj
  simp only [hm,map_sub,sub_eq_zero] at hred
  refine ⟨a,fun j => ?_,hred⟩
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [← hp]
  exact ha i

end Hensel

namespace RZ.Place

universe u

theorem henselian_dom {L k : Type*} [Field L] [Field k] [IsAlgClosed L] (p : Place L k) :
    HenselianLocalRing p.dom :=
  haveI : IsIntegrallyClosedIn p.dom L :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn L).mp inferInstance
  Deep.IsAIC.henselianLocalRing (.of_isIntegrallyClosedIn
    ((Deep.IsAIC.iff_isAlgClosed L).mpr inferInstance))

/-- Lift a natural square system over `k` with parameters and a solution
with zero tangent space. Any perturbation of the parameters over an
algebraically closed extension (specializing back via a place) admits a
corresponding perturbation of the solution. -/
theorem lift_of_dual
    {k L I : Type u} [Field k] [Field L] [IsAlgClosed L] [Finite I]
    (p : Place L k) (f : k →+* L) (hf : ∀ a, p.Maps (f a) a)
    {J : Type*} [Finite J] (card : Nat.card I = Nat.card J)
    {P : Type*}
    (sys : ∀ {S : Type u} [CommRing S], (k →+* S) → (P → S) → (I → S) → J → S)
    (nat : ∀ {S T : Type u} [CommRing S] [CommRing T] (i : k →+* S)
      (g : S →+* T) (s : P → S) (x : I → S) (j : J),
      g (sys i s x j) = sys (g.comp i) (g ∘ s) (g ∘ x) j)
    (s : P → k) (t : P → L) (h : ∀ i, p.Maps (t i) (s i))
    (x : I → k)
    (hx : ∀ j, sys (.id k) s x j = 0)
    (tangent : ∀ y : I → k[ε], (∀ i, (y i).fst = x i) →
      (∀ j, sys (algebraMap k k[ε]) (algebraMap k k[ε] ∘ s) y j = 0) →
      ∀ i, (y i).snd = 0) :
    ∃ a : I → L, (∀ j, sys f t a j = 0) ∧ ∀ i, p.Maps (a i) (x i) := by
  let ι : k →+* p.dom := f.codRestrict _ (fun a => (p.mem_dom).mpr ⟨_, hf a⟩)
  have hι (a) : p.toHom (ι a) = a := (p.maps_toHom _).unique (hf a)
  have hi : p.toHom.comp ι = .id _ := RingHom.ext hι
  let u (i : P) : p.dom := ⟨t i, (p.mem_dom).mpr ⟨_, h i⟩⟩
  have hu : p.toHom ∘ u = s := funext fun i => (p.maps_toHom (u i)).unique (h i)
  have hb : p.toHom ∘ (ι ∘ x) = x := funext fun _ => hι _
  have := p.henselian_dom
  obtain ⟨a,ha,ha'⟩ := Hensel.exists_lift_of_dual card p.toHom
    (fun g => sys (g.comp ι) (g ∘ u))
    (fun _ g y j => nat _ g _ y j)
    (ι ∘ x)
    (by rw [hi, hu, hb]; exact hx)
    (by
      intro y hy e
      rw [RingHom.comp_assoc, hi, RingHom.comp_id] at e
      apply tangent y (fun i => (hy i).trans (hι _))
      rw [← hu]
      exact e)
  refine ⟨p.dom.subtype ∘ a, fun j => (nat ι p.dom.subtype u a j).symm.trans ?_, fun i => ?_⟩
  · rw [show sys ι u a j = 0 from ha j, map_zero]
  · rw [← show p.toHom (a i) = _ from (ha' i).trans (hι _)]
    exact p.maps_toHom _

end RZ.Place

end OAI.NumberTheory.Transcendence
