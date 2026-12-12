module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryDefs
import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryBasic
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Groups.Affine.Rational

/-! # Monic coordinate equations for the cover

Proof of existence and specification of the effective lemma.
We form the characteristic polynomial as product over a fiber
(which is a translate of the kernel). The coefficients are regular
downstairs by descent through a surjective homomorphism, and rational
by twist invariance of the product construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Cover

open Matrix Groups Polynomial Effective

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}

def MonicCert (c : Cover G) (j : Bool × Fin c.m × Fin c.m) (d : ℕ)
    (a : Fin d → MvPolynomial (Bool × n × n) ℚ) : Prop :=
  ∀ y ∈ c.H.pts ℂ, glEntries y j ^ d +
    ∑ i, MvPolynomial.aeval (glEntries (c.q y)) (a i) * glEntries y j ^ (i : ℕ) = 0

/-- Assembly node. -/
class FinitenessToolkit : Prop where
  can : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT (G : Model n) (c : Cover G) (_ : c.Good) (j : Bool × Fin c.m × Fin c.m),
      FIND da : Σ d : ℕ, Fin d → MvPolynomial (Bool × n × n) ℚ, c.MonicCert j da.1 da.2)

namespace IsHom

lemma bijOn_mul {R : Type} [CommRing R] (h : c.IsHom R)
    {x : GL n R} {y} (hy : y ∈ c.fiber x) :
    Set.BijOn (fun z => y * z) (c.Z R) (c.fiber x) :=
  ⟨fun _ hz => h.mul_Z_fiber hy hz,
   fun _ _ _ _ he => mul_left_cancel he,
   fun _ hz => ⟨_, h.inv_mul_Z hy hz, mul_inv_cancel_left ..⟩⟩

lemma twist_fiber (h : c.IsHom ℂ) (σ : GalC) (x : GL n ℂ) :
    Set.BijOn (twist σ) (c.fiber x) (c.fiber (twist σ x)) := by
  have e (y) : twist σ y ∈ c.fiber (twist σ x) ↔ y ∈ c.fiber x := by
    rw [twist_gl_eq_map, twist_gl_eq_map, h.map_fiber_iff _ σ.injective]
  have bij : Function.Bijective (twist σ : GL (Fin c.m) ℂ → _) :=
    (twistEquiv σ).bijective
  refine ⟨fun y => (e y).mpr, bij.1.injOn, fun y => ?_⟩
  obtain ⟨z,rfl⟩ := bij.2 y
  exact fun hy => ⟨_, (e z).mp hy, rfl⟩

end IsHom

namespace Isogeny

variable (h : c.Isogeny ℂ)
include h

lemma surjective : Function.Surjective h.hom := by
  intro x
  obtain ⟨y,hy,he⟩ := h.surj (h.target.mem.mp x.prop)
  exact ⟨⟨y, h.source.mem.mpr hy⟩, Subtype.ext he⟩

lemma finite_fiber (x : G.group ℂ) : (c.fiber x.val).Finite := by
  obtain ⟨y,hy⟩ : (c.fiber x.val).Nonempty := h.surj (h.target.mem.mp x.prop)
  exact (h.bijOn_mul hy).finite_iff_finite.mp h.finite

variable (j : Bool × Fin c.m × Fin c.m)

def char (x : G.group ℂ) : ℂ[X] :=
  ∏ y ∈ (h.finite_fiber x).toFinset, (X - C (glEntries y j))


omit h in
private lemma prod_bijOn {α β M : Type} [CommMonoid M] {s : Set α} {t : Set β}
    {hs : s.Finite} {ht : t.Finite}
    {f : α → M} {g : β → M} {i : α → β}
    (h : Set.BijOn i s t) (he : ∀ a, f a = g (i a)) :
    ∏ a ∈ hs.toFinset, f a = ∏ b ∈ ht.toFinset, g b := by
  have hb : Set.BijOn i hs.toFinset ht.toFinset := by simpa
  exact Finset.prod_nbij i (fun _ hx => hb.mapsTo hx) hb.injOn hb.surjOn fun a _ => he a

lemma rationalOn (i : ℕ) :
    RationalOn ℚ (s := (G.group ℂ : Set (GL n ℂ))) (fun x => (h.char j x).coeff i) := by
  intro σ _ x hx hx'
  have e : (h.char j ⟨x,hx⟩).map σ.toRingHom = h.char j ⟨_,hx'⟩ := by
    rw [char, Polynomial.map_prod, char]
    apply prod_bijOn (h.twist_fiber σ x)
    intro a
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ← twist_glEntries]
    rfl
  exact (coeff_map σ.toRingHom _).symm.trans (congrArg (·.coeff i) e)

lemma char_hom (y : c.H.group ℂ) :
    h.char j (h.hom y) = ∏ z ∈ h.finite.toFinset, (X - C (glEntries (y.val * z) j)) :=
  (prod_bijOn (h.bijOn_mul (x := (h.hom y).val) ⟨h.source.mem.mp y.prop,rfl⟩) (fun _ => rfl)).symm

lemma regular_coeff (i : ℕ) : Regular (fun x => (h.char j x).coeff i) := by
  classical
  have : Affine (G.group ℂ) := h.target.closed.affine
  have : Affine (c.H.group ℂ) := h.source.closed.affine
  apply Regular.of_comp_surjective _ h.regular h.surjective
  simp only [Function.comp_def, char_hom]
  generalize h.finite.toFinset = s
  induction s using Finset.induction_on generalizing i with
  | empty => simp only [Finset.prod_empty]; fun_prop
  | @insert z s hz ih =>
    have hr := regular_glEntries.comp (show Regular (fun y : c.H.group ℂ => y.val * z) from by fun_prop)
    simp only [Finset.prod_insert hz]
    cases i with
    | zero =>
      have mul (p q : ℂ[X]) : (p*q).coeff 0 = p.coeff 0 * q.coeff 0 :=
        map_mul Polynomial.constantCoeff p q
      simp only [mul, coeff_sub, coeff_C_zero]
      exact (regular_const.sub (hr.apply j)).mul (ih _)
    | succ i => simp only [coeff_X_sub_C_mul]; exact (ih _).sub ((hr.apply j).mul (ih _))

theorem monicCert : ∃ d a, c.MonicCert j d a := by
  let d := h.finite.toFinset.card
  have (i : Fin d) := ((zInducing_glEntries.restrict _).regular_rationalOn_iff
      (equivariantOver_glEntries.restrict _) h.target.definedOver).mp
    ⟨h.regular_coeff j i, h.rationalOn j i⟩
  choose a ha using this
  refine ⟨d,a,fun y hy => ?_⟩
  let x := h.hom ⟨y,h.source.mem.mpr hy⟩
  have eval0 : (h.char j x).eval (glEntries y j) = 0 := by
    rw [char, eval_prod]
    exact Finset.prod_eq_zero (((h.finite_fiber x).mem_toFinset).mpr
      (show y ∈ c.fiber x.val from ⟨hy,rfl⟩)) (by simp)
  have deg : (h.char j x).natDegree = d := by
    rw [char_hom, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp [d]
  have hm : (h.char j x).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  rw [hm.as_sum, deg, ← Fin.sum_univ_eq_sum_range, eval_add, eval_finsetSum] at eval0
  have e i : MvPolynomial.aeval (glEntries (c.q y)) (a i) = (h.char j x).coeff i := ha i x
  simpa only [e, eval_mul, eval_C, eval_pow, eval_X] using eval0

end Isogeny
end OAI.NumberTheory.Transcendence.MumfordTate.J.Cover
