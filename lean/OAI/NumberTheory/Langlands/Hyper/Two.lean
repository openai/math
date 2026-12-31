module

public import OAI.NumberTheory.Langlands.Hyper.Unit
public import OAI.NumberTheory.Langlands.Hyper.Construct

/-!
# Two-term complexes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {P Q P' Q' : Sys k C}

/-- Two-term complex on f in degrees i,i+1. -/
abbrev two (i : ℤ) (f : P.Hom Q) : Coeff k C := (f.single i).fiber

namespace two

variable (i : ℤ) (f : P.Hom Q)

lemma d (X : C) (x) : ((two i f).dg X).d x = (0, f.app X x.1) :=
  Prod.ext rfl (sub_zero _)

lemma scale (X : C) (t : kˣ) (x) :
    ((two i f).dg X).scale t x = ((t:k)^i • x.1, (t:k)^(i+1) • x.2) := by
  rw [zpow_add₀ t.ne_zero, mul_comm, mul_smul]
  rfl

lemma res {X Y} (u : X ⟶ Y) (x) : (two i f).res u x = (P.res u x.1, Q.res u x.2) := rfl

def map (f' : P'.Hom Q') (l : P.Hom P') (r : Q.Hom Q')
    (h : ∀ X x, r.app X (f.app X x) = f'.app X (l.app X x)) :
    Cycle (two i f) (two i f') 0 :=
  .mk (fun X => (l.app X).prodMap (r.app X))
    (fun u x => Prod.ext (l.natural u x.1) (r.natural u x.2))
    (fun X => Grade.degree_zero_iff.mpr fun t x => by
      rw [scale, scale]
      exact Prod.ext (map_smul (l.app X) _ x.1).symm (map_smul (r.app X) _ x.2).symm)

    (fun X x => by
      rw [d, d]
      exact Prod.ext (map_zero (l.app X)).symm (h X x.1).symm)

end two

end OAI.NumberTheory.Langlands.Hyper
