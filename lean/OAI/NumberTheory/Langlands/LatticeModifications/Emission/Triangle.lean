module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Admits.Projection
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Chain

/-!
# Triangle of projectors

When the raw sails compose over common denominators (`Chains`), and we
can share denominators, we obtain a triangle of specializations. This file:
the rep lemma.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG

section
variable {C : Type*} [Category* C] {X X' X'' Y Y' Y'' : C}

/-- Across identifications e and d: an arrow is represented by denominator
and numerator. Keep exactly `Carry.commute` shape. -/
abbrev Fraction (f : X ⟶ Y) (e : X ≅ X') (d : Y ≅ Y')
    (p : X' ⟶ X') (g : X' ⟶ Y') :=
  p ≫ e.inv ≫ f ≫ d.hom = g

variable {f : X ⟶ Y} {g : X' ⟶ Y'} {e : X ≅ X'} {d : Y ≅ Y'}
variable {p : X' ⟶ X'}

theorem Fraction.comp {f' : X'' ⟶ Y''} {p' q : X'' ⟶ X''}
    {e' : X' ≅ X''} {d' : Y' ≅ Y''}
    (h : Fraction f e d p g)
    (hp : Fraction p e' e' q p')
    (hg : Fraction g e' d' q f') :
    Fraction f (e ≪≫ e') (d ≪≫ d') p' f' := by
  unfold Fraction
  rw [← hp, ← hg, ← h]
  simp

theorem Fraction.compare {X₁ Y₁ : C} {f₁ : X₁ ⟶ Y₁} {e₁ : X₁ ≅ X'} {d₁ : Y₁ ≅ Y'}
    (hp : IsIso p)
    (h : Fraction f e d p g) (h₁ : Fraction f₁ e₁ d₁ p g) :
    f ≫ (d ≪≫ d₁.symm).hom = (e ≪≫ e₁.symm).hom ≫ f₁ := by
  rw [← cancel_epi e.inv, ← cancel_mono d₁.hom]
  simpa using (cancel_epi p).mp ((show _ = _ from h).trans h₁.symm)

theorem Fraction.id_comp {f' : X'' ⟶ Y''} {e' : X' ≅ X''} {d' : Y' ≅ Y''}
    (h : Fraction f e d (𝟙 _) g) (hg : Fraction g e' d' (𝟙 _) f') :
    Fraction f (e ≪≫ e') (d ≪≫ d') (𝟙 _) f' :=
  h.comp (by simp [Fraction]) hg

end

open scoped Ac
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I J L : Type}
variable {x : Lot K I} {y : Lot K J} {z : Lot K L}
variable {b : x.U.Branch y.U} {c : y.U.Branch z.U}
variable {D : Type} [AddCommGroup D] {eff : D → Prop}
variable {C : Type*} [Category* C]
variable {P : Projector x y b} {p : P.Admits}
variable {X : (x.core.seeds eff).Rep C} {Y : (y.core.seeds eff).Rep C}

section

variable (a : (p.signal eff).Carry X Y)
variable {i j : x.core.V}

include a

theorem Signal.Carry.vertical (i : x.core.V) {u v} (g : (PIT.relief eff).edge u v) :
    Fraction (X.map (.vertical i g)) (a.iso (i,u)) (a.iso (i,v)) (𝟙 _)
      (Y.map (.vertical (p.image i) g)) :=
  a.commute (.vertical (G := x.core.graph) (H := PIT.relief eff) i g) ()

theorem Signal.Carry.horizontal (f : x.core.edge i j) (u : D)
    (s : P.Sale (c := i.val) (d := j.val) f) :
    Fraction (X.map (.horizontal (G := x.core.graph) (H := PIT.relief eff)
        (x := i) (y := j) f u)) (a.iso (i,u)) (a.iso (j,u))
      (Y.map (.horizontal (G := y.core.graph) (H := PIT.relief eff)
        (x := p.image i) (y := p.image i) s.den u))
      (Y.map (.horizontal (G := y.core.graph) (H := PIT.relief eff)
        (x := p.image i) (y := p.image j) s.num u)) :=
  a.commute (.horizontal (G := x.core.graph) (H := PIT.relief eff)
        (x := i) (y := j) f u) s

theorem Signal.Carry.den (f : x.core.edge i j) (u : D)
    (s : P.Sale (c := i.val) (d := j.val) f) :
    IsIso (Y.map (.horizontal (G := y.core.graph) (H := PIT.relief eff)
        (x := p.image i) (y := p.image i) s.den u)) :=
  a.isIso (.horizontal (G := x.core.graph) (H := PIT.relief eff)
        (x := i) (y := j) f u) s

end

variable {Q : Projector y z c} {q : Q.Admits} {Z : (z.core.seeds eff).Rep C}
variable {R : Projector x z (b.trans c)} {r : R.Admits}
variable {X' : (x.core.seeds eff).Rep C}

/-- Rep comparison for a triangle of projectors. On each horizontal edge:
sell across p, then across q sell numerator and denominator with common
denominator. By Chains this gives us a direct sale across r:
use the r-carry to get invertibility of that final denominator and compare. -/
def Signal.Carry.triangle
    (chain : P.scope.Chains Q.scope R.scope)
    (share : Q.Shares)
    (a : (p.signal eff).Carry X Y)
    (d : (q.signal eff).Carry Y Z)
    (e : (r.signal eff).Carry X' Z) :
    X ≅ X' :=
  Graph.Rep.isoMk
    (fun i => (a.iso i ≪≫ d.iso _) ≪≫ (e.iso i).symm)
    (by
      intro i j h
      cases h with
      | vertical i f =>
        exact Fraction.compare (by infer_instance) ((a.vertical i f).id_comp
          (d.vertical (p.image i) f)) (e.vertical i f)
      | @horizontal i j f u =>
        obtain ⟨s⟩ := p.sale i j f
        obtain ⟨t,l,hl,hs⟩ := share (p.image i) (p.image j) s.num s.peg s.legal
        let t' : Q.Sale s.den :=
          ⟨t.peg,t.legal,⟨_,hl⟩,hs.pure⟩
        let v : R.Sale (c := i.val) (d := j.val) f :=
          ⟨l,hl,t.num,chain _ _ _ _ _ _ _ _ s.sail hs t.sail⟩
        exact Fraction.compare (e.den f u v)
          ((a.horizontal f u s).comp
            (d.horizontal (i := p.image i) (j := p.image i) s.den u t')
            (d.horizontal (i := p.image i) (j := p.image j) s.num u t))
          (e.horizontal f u v))

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
