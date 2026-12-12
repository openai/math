module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Section
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.RingView
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellDefs
public import OAI.NumberTheory.Transcendence.Geo.SA.EffScheme

/-!
# Displaying the KZ solution variety by affine coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology

open AlgebraicGeometry CategoryTheory Effective

variable {n m k : ℕ}

namespace Eqns

open MvPolynomial

variable (p : Rect.Eqns n m) {A : Type}

/-- Layout of generators: Jacobian inverse, then x, y. -/
def slot (n m : ℕ) : Fin n ⊕ Fin m → Fin (n+m+1) :=
  Fin.succ ∘ finSumFinEquiv

def pack (j : A) (xx : Fin n → A) (yy : Fin m → A) : Fin (n+m+1) → A :=
  Fin.cons j (Sum.elim xx yy ∘ finSumFinEquiv.symm)

@[simp] lemma pack_zero (j : A) (xx : Fin n → A) (yy : Fin m → A) : pack j xx yy 0 = j :=
  Fin.cons_zero ..

@[simp] lemma pack_slot (j : A) (xx : Fin n → A) (yy : Fin m → A) (i) :
    pack j xx yy (slot n m i) = Sum.elim xx yy i := by simp [pack, slot]

lemma slot_ext {f g : Fin (n+m+1) → A} (h : f 0 = g 0)
    (h' : ∀ i, f (slot n m i) = g (slot n m i)) : f = g := by
  funext i
  refine Fin.cases h (fun k => ?_) i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective k
  exact h' j

def equations : Effective.Eqns ℚ (Fin (n+m+1)) :=
  ⟨(rename (slot n m) p.J * X 0 - 1) ::
    List.ofFn (fun i => rename (slot n m) (p i))⟩

lemma solves_iff [CommRing A] [Algebra ℚ A] (r : Fin (n+m+1) → A) :
    p.equations.Solves (algebraMap ℚ A) r ↔
      aeval (r ∘ slot n m) p.J * r 0 = 1 ∧
      ∀ i, aeval (r ∘ slot n m) (p i) = 0 := by
  change (∀ q ∈ p.equations.rels, aeval r q = 0) ↔ _
  simp [equations, aeval_rename, sub_eq_zero]

def inverseJ : p.Coord := Ring.inverse (p.quotLoc p.J)
def gen : Fin (n+m+1) → p.Coord := pack p.inverseJ p.x p.y

lemma mul_inverseJ : p.quotLoc p.J * p.inverseJ = 1 :=
  Ring.mul_inverse_cancel _ p.unit_J

lemma gen_solves : p.equations.Solves (algebraMap ℚ p.Coord) p.gen := by
  rw [p.solves_iff, gen, show pack _ _ _ ∘ slot n m = _ from
    funext (pack_slot p.inverseJ p.x p.y), pack_zero]
  exact ⟨by rw [p.aeval_xy, p.mul_inverseJ], p.sol.1⟩

lemma exists_lift [CommRing A] (ρ : ℚ →+* A) (a : Fin (n+m+1) → A) (ha : p.equations.Solves ρ a) :
    ∃ f : p.Coord →+* A, f.comp (algebraMap ℚ _) = ρ ∧ f ∘ p.gen = a := by
  let := ρ.toAlgebra
  let x := a ∘ slot n m ∘ Sum.inl
  let y := a ∘ slot n m ∘ Sum.inr
  change p.equations.Solves (algebraMap ℚ A) a at ha
  have e : a ∘ slot n m = Sum.elim x y := funext (by rintro (_ | _) <;> rfl)
  rw [p.solves_iff, e] at ha
  have h : p.Sol x y := ⟨ha.2, isUnit_iff_exists_inv.mpr ⟨_, ha.1⟩⟩
  refine ⟨h.lift.toRingHom, Subsingleton.elim .., slot_ext ?_ ?_⟩
  · change h.lift (p.gen 0) = a 0
    apply h.2.mul_left_cancel
    rw [ha.1, ← h.lift_quotLoc, gen, pack_zero, ← map_mul, p.mul_inverseJ, map_one]
  · intro i
    change h.lift (p.gen _) = _
    rw [gen, pack_slot]
    cases i
    · exact h.lift_x _
    · exact h.lift_y _

@[implicit_reducible] def display : RingView (algebraMap ℚ p.Coord) where
  n := n+m+1
  eqns := p.equations
  gen := p.gen
  solves := p.gen_solves
  lift_exists := p.exists_lift
  ext {B} _ f g _ h := by
    let := (f.comp (algebraMap ℚ p.Coord)).toAlgebra
    have hh (j) : f.toRatAlgHom (Sum.elim p.x p.y j) = g.toRatAlgHom (Sum.elim p.x p.y j) := by
      rw [← pack_slot p.inverseJ]
      exact congrFun h _
    have e : f.toRatAlgHom = g.toRatAlgHom :=
      p.hom_ext (fun _ => hh (.inl _)) (fun _ => hh (.inr _))
    exact congrArg AlgHom.toRingHom e

instance frame : AGFrame p.space := p.display.frameSpec

lemma arity : AGFrame.arity p.space = n+m+1 := rfl

instance cellRep : CellRep p.diagram.cell where
  toIndexRep := inferInstanceAs (ERep (Σ k, FaceIdx n k))
  frame i := (p.onFace i.2).frame

/-- A name in terms of the (x, y) coordinates. -/
def digits (xx : Fin n → ℂ) (yy : Fin m → ℂ) : Fin (n+m+1) → ℂ :=
  pack (aeval (Sum.elim xx yy) p.J)⁻¹ xx yy

lemma names_digits {s : (Sp ℚ).pt ℂ} (t : p.space.pt s) {xx : Fin n → ℂ} {yy : Fin m → ℂ}
    (hx : ∀ i, p.read t (p.x i) = xx i) (hy : ∀ i, p.read t (p.y i) = yy i) :
    AGFrame.names (X := p.space) (p.digits xx yy) t.val := by
  change pack _ xx yy = p.read t ∘ p.gen
  rw [gen]
  apply slot_ext
  · rw [Function.comp_apply, pack_zero, pack_zero]
    have e : p.read t (p.quotLoc p.J) = aeval (Sum.elim xx yy) p.J := by
      rw [p.map_quotLoc, show p.read t ∘ p.x = xx from funext hx,
        show p.read t ∘ p.y = yy from funext hy]
    rw [← e]
    apply (p.unit_J.map (p.read t)).mul_left_cancel
    rw [← map_mul, p.mul_inverseJ, map_one, mul_inv_cancel₀ (p.unit_J.map _).ne_zero]
  · intro i
    rw [Function.comp_apply, pack_slot, pack_slot]
    cases i
    · exact (hx _).symm
    · exact (hy _).symm

end Eqns

namespace Leaf.Good
open Betti AGFrame

variable {l : Leaf n} (h : l.Good) (s : (Sp ℚ).pt ℂ)

/-- Display of the simplex by affine coordinate names. -/
def named (b : simplex n) : CName l.p.space where
  pt := (h.sing s b).val
  name := l.p.digits (fun i => times b i) (fun i => l.y (times b) i)
  names := l.p.names_digits _ (h.read_x s b) (h.read_y s b)

lemma named_code (b : simplex n) :
    ((h.named s b).base : ℚ → ℂ) = fun r : ℚ => (r : ℂ) :=
  congrArg (fun f : ℚ →+* ℂ => ⇑f)
    (show _ = algebraMap ℚ ℂ from Subsingleton.elim _ _)

lemma named_name (b : simplex n) :
    (h.named s b).name = l.p.digits (fun i => times b i) (fun i => l.y (times b) i) := rfl

lemma named_pt (b : simplex n) :
    (h.named s b).pt = (h.sing s b).val := rfl

end Leaf.Good
end OAI.NumberTheory.Transcendence.Rect
