module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.SmoothCenter
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Idempotents

/-!
# Graph equations around a smooth closed subscheme

Take a tuple f of n polynomials in n variables, let J be its Jacobian.
We construct an auxiliary system, the "graph equations":
in addition to the original variables x, introduce an idempotent matrix E
which is required to commute with J and kill f.

The purpose of E is to model the projection matrix one gets from
a split conormal sequence. Later we apply this when f presents
a smooth closed subscheme to first order in a split fashion
(specifically f is x minus its retraction, to first order).
There the Jacobian itself can play the role of E.
But to lift a smooth deformation we want to lift exact equations,
and the normal bundle is not necessarily even stably free.
The equation Ef = 0 cuts out a zero locus with just the right
number of local constraints.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Lift

open Function (Surjective)
open scoped Matrix
open MvPolynomial

universe u
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (f : ι → MvPolynomial ι R)

def val (x : ι → A) : ι → A := fun i => aeval x (f i)

def J (x : ι → A) : Matrix ι ι A :=
  .of fun i k => aeval x (pderiv k (f i))

omit [Fintype ι] [DecidableEq ι] in
lemma val_map (q : A →ₐ[R] B) (x : ι → A) : q ∘ val f x = val f (q ∘ x) :=
  funext fun _ => AlgHom.congr_fun (comp_aeval x q) _

lemma J_map (q : A →ₐ[R] B) (x : ι → A) :
    q.mapMatrix (J f x) = J f (q ∘ x) :=
  Matrix.ext fun _ _ => AlgHom.congr_fun (comp_aeval x q) _

lemma vec_map (q : A →ₐ[R] B) (E : Matrix ι ι A) (x : ι → A) :
    q ∘ (E *ᵥ x) = q.mapMatrix E *ᵥ (q ∘ x) :=
  funext fun _ => q.toRingHom.map_mulVec E x _

lemma val_add (x y : ι → A) (hy : ∀ i j, y i * y j = 0) :
    val f (x+y) = val f x + J f x *ᵥ y := by
  suffices h : ∀ p : MvPolynomial ι R,
      aeval (x+y) p = aeval x p + ∑ j, aeval x (pderiv j p) * y j from
    funext fun i => h (f i)
  intro p
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    simp only [pderiv_mul, map_mul, hp, map_add, aeval_X, Pi.add_apply,
      add_mul, Finset.sum_add_distrib]
    have e : ∑ j, (aeval x p * aeval x (pderiv j (X i : MvPolynomial ι R))) * y j =
        aeval x p * y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ ne
        simp [pderiv_X, Pi.single_eq_of_ne, Ne.symm ne]
      · simp
    have e' : (∑ j, aeval x (pderiv j p) * y j) * (x i + y i) =
        ∑ j, aeval x (pderiv j p) * x i * y j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_add, mul_assoc _ _ (y i), hy, mul_zero, add_zero]
      ring
    rw [e, e']
    ring

/-- Graph equations. -/
structure Graph (x : ι → A) (E : Matrix ι ι A) : Prop where
  idem : E * E = E
  comm : E * J f x = J f x * E
  zero : E *ᵥ val f x = 0

omit [DecidableEq ι] in
lemma Graph.of_j {x : ι → A} (h : J f x * J f x = J f x) (z : val f x = 0) :
    Graph f x (J f x) where
  idem := h
  comm := rfl
  zero := by rw [z, Matrix.mulVec_zero]

/-- Universal point. -/
structure Rep (x : ι → B) (E : Matrix ι ι B) : Prop where
  graph : Graph f x E
  fp : Algebra.FinitePresentation R B
  lift {T : Type u} [CommRing T] [Algebra R T] {y : ι → T} {F : Matrix ι ι T}
    (h : Graph f y F) : ∃ g : B →ₐ[R] T, g ∘ x = y ∧ g.mapMatrix E = F
  ext {T : Type u} [CommRing T] [Algebra R T] {g h : B →ₐ[R] T}
    (hx : g ∘ x = h ∘ x) (he : g.mapMatrix E = h.mapMatrix E) : g = h

namespace Rep

private def error (x : ι → A) (E : Matrix ι ι A) : (ι × ι ⊕ ι × ι ⊕ ι) → A
  | .inl ij => (E * E - E) ij.1 ij.2
  | .inr (.inl ij) => (E * J f x - J f x * E) ij.1 ij.2
  | .inr (.inr i) => (E *ᵥ val f x) i

omit [DecidableEq ι] in
private lemma error_zero (x : ι → A) (E : Matrix ι ι A) :
    (∀ j, error f x E j = 0) ↔ Graph f x E := by
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (Matrix.ext fun i k => h (.inl (i, k))),
      sub_eq_zero.mp (Matrix.ext fun i k => h (.inr (.inl (i, k)))),
      funext fun i => h (.inr (.inr i))⟩
  · rintro h (ij|ij|i)
    · simp [error, h.idem]
    · simp [error, h.comm]
    · simp [error, h.zero]

private lemma maps (x : ι → A) (E : Matrix ι ι A) (q : A →ₐ[R] B) :
    Ideal.span (Set.range (error f x E)) ≤ RingHom.ker q ↔
      Graph f (q ∘ x) (q.mapMatrix E) := by
  rw [Ideal.span_le, Set.range_subset_iff, ← error_zero]
  refine forall_congr' fun j => ?_
  change q (error f x E j) = 0 ↔ _
  suffices h : q (error f x E j) = error f (q ∘ x) (q.mapMatrix E) j from by rw [h]
  rcases j with ij|ij|i
  · change (q.mapMatrix (E*E - E)) _ _ = _
    rw [map_sub, map_mul]; rfl
  · change (q.mapMatrix (E*J f x - J f x*E)) _ _ = _
    rw [map_sub, map_mul, map_mul, J_map]; rfl
  · change (q ∘ (E *ᵥ val f x)) _ = _
    rw [vec_map, val_map]; rfl

lemma exists_rep :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S)
      (x : ι → S) (E : Matrix ι ι S), Rep f x E := by
  let P := MvPolynomial (ι ⊕ ι × ι) R
  let x : ι → P := fun i => X (.inl i)
  let E : Matrix ι ι P := .of fun i j => X (.inr (i, j))
  let I := Ideal.span (Set.range (error f x E))
  let q := Ideal.Quotient.mkₐ R I
  refine ⟨P ⧸ I, inferInstance, inferInstance, q ∘ x, q.mapMatrix E, ?_, ?_, ?_, ?_⟩
  · exact (maps f x E q).mp (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
  · exact Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))
  · intro T _ _ y F h
    let g : P →ₐ[R] T := aeval (Sum.elim y (fun ij => F ij.1 ij.2))
    have gx : g ∘ x = y := funext fun _ => aeval_X ..
    have ge : g.mapMatrix E = F := Matrix.ext fun _ _ => aeval_X ..
    have gi : I ≤ RingHom.ker g := (maps f x E g).mpr (by rw [gx, ge]; exact h)
    exact ⟨Ideal.Quotient.liftₐ _ g gi, gx, ge⟩
  · intro T _ _ g h gx ge
    suffices e : g.comp q = h.comp q by
      ext a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact AlgHom.congr_fun e b
    ext j
    rcases j with i|⟨i, j⟩
    · exact congrFun gx i
    · exact congrFun (congrFun ge i) j

end Rep

variable {f}

lemma Graph.map {x : ι → A} {E : Matrix ι ι A} (h : Graph f x E) (q : A →ₐ[R] B) :
    Graph f (q ∘ x) (q.mapMatrix E) where
  idem := by rw [← map_mul, h.idem]
  comm := by rw [← J_map, ← map_mul, h.comm, map_mul]
  zero := by rw [← val_map, ← vec_map, h.zero]; funext i; exact map_zero _

/-! ### The central test

Consider lifting a graph point (x, E) through surjection q with
square-zero kernel K. Assume that "at the center", J=E and f=0;
that is, discrepancies annihilate K.
Lift E as idempotent, then x by an infinitesimal correction
to achieve Ef=0. Finally, adjust E to commute with J by
adding both off-diagonal blocks of J relative to E.
-/

variable {C : Type u} [CommRing C] [Algebra R C]

lemma mm (q : A →ₐ[R] B) (r : A →ₐ[R] C)
    (h : ∀ x y, q x = 0 → r y = 0 → x * y = 0)
    {E F : Matrix ι ι A} (he : q.mapMatrix E = 0) (hf : r.mapMatrix F = 0) :
    E * F = 0 :=
  Matrix.ext fun i k => Finset.sum_eq_zero fun j _ =>
    h _ _ (congrFun (congrFun he i) j) (congrFun (congrFun hf j) k)

lemma mv (q : A →ₐ[R] B) (r : A →ₐ[R] C)
    (h : ∀ x y, q x = 0 → r y = 0 → x * y = 0)
    {E : Matrix ι ι A} {y : ι → A} (he : q.mapMatrix E = 0) (hy : r ∘ y = 0) :
    E *ᵥ y = 0 :=
  funext fun i => Finset.sum_eq_zero fun j _ =>
    h _ _ (congrFun (congrFun he i) j) (congrFun hy j)

private lemma lift_idem (q : A →ₐ[R] B) (hq : Surjective q)
    (h : ∀ x y, q x = 0 → q y = 0 → x * y = 0)
    (E : Matrix ι ι B) (he : E * E = E) :
    ∃ F, F * F = F ∧ q.mapMatrix F = E := by
  exact exists_isIdempotentElem_eq_of_ker_isNilpotent (q.mapMatrix (m := ι)).toRingHom
    (fun F hf => ⟨2, (sq F).trans (mm q q h hf hf)⟩)
    E ⟨Matrix.of fun i j => (hq (E i j)).choose,
      Matrix.ext fun i j => (hq (E i j)).choose_spec⟩ he

private lemma adjust (q : A →ₐ[R] B) (r : A →ₐ[R] C)
    (hs : ∀ x y, q x = 0 → q y = 0 → x * y = 0)
    (h : ∀ x y, q x = 0 → r y = 0 → x * y = 0)
    (E F : Matrix ι ι A) (he : E * E = E)
    (hr : r.mapMatrix F = r.mapMatrix E)
    (hc : q.mapMatrix (E*F) = q.mapMatrix (F*E)) :
    ∃ X, q.mapMatrix X = q.mapMatrix E ∧ X * X = X ∧ X * F = F * X := by
  let d := E*F - F*E
  have qd : q.mapMatrix d = 0 := by unfold d; rw [ map_sub, hc, sub_self]
  have off : E*d + d*E = d := by
    unfold d
    rw [mul_sub, sub_mul, ← mul_assoc, he, mul_assoc E F, mul_assoc F, he]
    abel
  let c := E*d - d*E
  have qc : q.mapMatrix c = 0 := by unfold c; rw [map_sub, map_mul, map_mul, qd, mul_zero, zero_mul, sub_self]
  have t : E*(d*E) = 0 := by
      apply add_left_cancel (a := E*d)
      nth_rw 1 [← he]
      rw [mul_assoc, ← mul_add, off, add_zero]
  have ec : E*c = E*d := by
    unfold c; rw [mul_sub, t, ← mul_assoc, he, sub_zero]
  have ce : c*E = -(d*E) := by
    unfold c
    rw [sub_mul, mul_assoc, mul_assoc, he]
    rw [t, zero_sub]
  have rfe : r.mapMatrix (F-E) = 0 := by rw [map_sub, hr, sub_self]
  refine ⟨E+c, by rw [map_add, qc, add_zero], ?_, ?_⟩
  · rw [add_mul, mul_add, mul_add, he, ec, ce, mm q q hs qc qc]
    unfold c
    abel
  · have r1 := mm q r h qc rfe
    have r2 := mm r q (fun x y a b => (mul_comm x y).trans (h _ _ b a)) rfe qc
    rw [mul_sub, sub_eq_zero] at r1
    rw [sub_mul, sub_eq_zero] at r2
    rw [add_mul, mul_add, r1, r2, ec, ce, ← sub_eq_zero]
    calc
      _ = E*F - F*E - (E*d + d*E) := by abel
      _ = 0 := by rw [off]; exact sub_self _

lemma Graph.lift {y : ι → B} {F : Matrix ι ι B} (hy : Graph f y F)
    (q : A →ₐ[R] B) (hq : Surjective q)
    (p : B →ₐ[R] C) (hj : J f (p ∘ y) = p.mapMatrix F)
    (hv : val f (p ∘ y) = 0)
    (h : ∀ x z, p (q x) = 0 → q z = 0 → x * z = 0) :
    ∃ x E, Graph f x E ∧ q ∘ x = y ∧ q.mapMatrix E = F := by
  let r := p.comp q
  have hs (x z) (a : q x = 0) : q z = 0 → x * z = 0 :=
    h x z (by rw [a, map_zero])
  have hqr (x z) (a : q x = 0) (b : r z = 0) : x * z = 0 :=
    (mul_comm x z).trans (h _ _ b a)
  obtain ⟨E, he, qe⟩ := lift_idem q hq hs F hy.idem
  have je (x : ι → A) (ex : q ∘ x = y) :
      r.mapMatrix (J f x) = r.mapMatrix E := by
    rw [J_map]
    change J f (p ∘ q ∘ x) = p.mapMatrix (q.mapMatrix E)
    rw [ex, hj, qe]
  obtain ⟨x, ex, z⟩ : ∃ x, q ∘ x = y ∧ E *ᵥ val f x = 0 := by
    choose x qx using fun i => hq (y i)
    have qx' : q ∘ x = y := funext qx
    let v := -(E *ᵥ val f x)
    have zq : q ∘ (E *ᵥ val f x) = 0 := by
      rw [vec_map, qe, val_map, qx', hy.zero]
    have qv : q ∘ v = 0 := funext fun i =>
      (map_neg q _).trans (neg_eq_zero.mpr (congrFun zq i))
    have ej : (J f x - E) *ᵥ v = 0 :=
      mv r q h (by rw [map_sub, je x qx', sub_self]) qv
    rw [Matrix.sub_mulVec, sub_eq_zero] at ej
    have vv : ∀ i j, v i * v j = 0 :=
      fun i j => hs _ _ (congrFun qv i) (congrFun qv j)
    refine ⟨x+v, funext fun i => ?_, ?_⟩
    · have zi : q (v i) = 0 := congrFun qv i
      rw [Function.comp_apply, Pi.add_apply, map_add, zi, add_zero, qx]
    · rw [val_add f x v vv, ej, Matrix.mulVec_add, Matrix.mulVec_mulVec, he]
      unfold v
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, he, add_neg_cancel]
  obtain ⟨X, qx, xx, xc⟩ := adjust q r hs hqr E (J f x) he (je x ex) (by
    rw [map_mul, map_mul, qe, J_map, ex, hy.comm])
  refine ⟨x, X, ⟨xx, xc, ?_⟩, ex, qx.trans qe⟩
  have zv : r ∘ val f x = 0 := by
    rw [val_map]; change val f (p ∘ q ∘ x) = 0; rw [ex, hv]
  have eq : (X-E) *ᵥ val f x = 0 := mv q r hqr (by rw [map_sub, qx, sub_self]) zv
  rwa [Matrix.sub_mulVec, z, sub_zero] at eq

lemma Rep.central {y : ι → B} {F : Matrix ι ι B} (rep : Rep f y F)
    (p : B →ₐ[R] A) (hj : J f (p ∘ y) = p.mapMatrix F)
    (hv : val f (p ∘ y) = 0) :
    CentralTest R (RingHom.ker p) := by
  intro T _ _ q hq h
  obtain ⟨x, E, hx, qx, qe⟩ := rep.graph.lift q hq p hj hv h
  obtain ⟨g, gy, ge⟩ := rep.lift hx
  have e : q.comp g = AlgHom.id R B :=
    rep.ext (show q ∘ g ∘ y = y by rw [gy, qx])
      (show q.mapMatrix (g.mapMatrix F) = F by rw [ge, qe])
  exact ⟨g, AlgHom.congr_fun e⟩

lemma Graph.eq {x : ι → A} {E : Matrix ι ι A} (g : Graph f x E)
    (q : A →ₐ[R] B) (h : ∀ a b, q a = 0 → q b = 0 → a * b = 0)
    (hj : J f (q ∘ x) = q.mapMatrix E)
    (he : J f x * J f x = J f x) :
    E = J f x := by
  have hq : q.mapMatrix (E - J f x) = 0 := by rw [map_sub, J_map, hj, sub_self]
  have z := mm q q h hq hq
  rw [mul_sub, sub_mul, sub_mul, g.idem, he, ← g.comm, sub_eq_zero] at z
  have e := congrArg (E * ·) z
  rw [mul_sub, g.idem, mul_sub, ← mul_assoc, g.idem, sub_self, sub_eq_zero] at e
  rw [← e, sub_self] at z
  exact sub_eq_zero.mp z.symm

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Lift
