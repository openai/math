module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Universal

/-!
# Big torsors
Supplement: torsor statements also for coefficient groups in the larger universe.
Definitions and elementary calculus adapted from Coeff.{Universal,TorsorCalc}.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

open Sites CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}

/-- A right [G]-torsor: a sheaf with right [G]-action, free and transitive on pairs
of sections and locally inhabited. -/
structure BigTorsor (D : Display k) (G : Type 1) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] where
  presheaf : D.Psh
  isSheaf : Presheaf.IsSheaf D.J presheaf
  act {X : D.Test} : presheaf.obj (op X) → C(X.base.space, G) → presheaf.obj (op X)
  act_one {X : D.Test} (p : presheaf.obj (op X)) : act p 1 = p
  act_mul {X : D.Test} (p : presheaf.obj (op X)) (g h) : act p (g * h) = act (act p g) h
  natural {X Y : D.Test} (f : X ⟶ Y) (p) (g) :
    presheaf.map f.op (act p g) = act (presheaf.map f.op p) (g.comp (locMap f))
  regular {X : D.Test} (p : presheaf.obj (op X)) : Function.Bijective (act p)
  inhabit (X : D.Test) : Locally X (fun Y _ => Nonempty (presheaf.obj (op Y)))

namespace BigTorsor

variable {G : Type 1} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (P : BigTorsor D G)

/-- Type of sections. -/
abbrev obj (X : D.Test) := P.presheaf.obj (op X)

/-- Restrict sections. -/
def res (f : X ⟶ Y) : P.obj Y → P.obj X := P.presheaf.map f.op

@[simp] theorem res_id (p : P.obj X) : P.res (𝟙 X) p = p := by simp [res]

@[simp] theorem res_comp (f : X ⟶ Y) (g : Y ⟶ Z) (p) :
    P.res (f ≫ g) p = P.res f (P.res g p) := by simp [res]

@[simp] theorem res_act (f : X ⟶ Y) (p : P.obj Y) (g) :
    P.res f (P.act p g) = P.act (P.res f p) (g.comp (locMap f)) := P.natural ..

/-- Coordinates of q in the frame p. -/
def coord (p q : P.obj X) := (P.regular p).2 q |>.choose

@[simp] theorem act_coord (p q : P.obj X) : P.act p (P.coord p q) = q :=
  (P.regular p).2 q |>.choose_spec

@[simp] theorem coord_act (p : P.obj X) (g) : P.coord p (P.act p g) = g :=
  (P.regular p).1 (P.act_coord ..)

@[simp] theorem coord_self (p : P.obj X) : P.coord p p = 1 :=
  (P.regular p).1 (by rw [P.act_coord, P.act_one])

attribute [simp] act_one

theorem act_eq_iff (p q : P.obj X) (g) : P.act p g = q ↔ g = P.coord p q :=
  ⟨fun h => h ▸ (P.coord_act ..).symm, fun h => h ▸ P.act_coord ..⟩

theorem coord_mul (p q r : P.obj X) :
    P.coord p q * P.coord q r = P.coord p r := by
  rw [← P.act_eq_iff, P.act_mul]
  simp

@[simp] theorem coord_inv (p q : P.obj X) : (P.coord p q)⁻¹ = P.coord q p :=
  inv_eq_of_mul_eq_one_left ((P.coord_mul ..).trans (P.coord_self _))

theorem coord_res (f : X ⟶ Y) (p q : P.obj Y) :
    P.coord (P.res f p) (P.res f q) = (P.coord p q).comp (locMap f) := by
  symm
  rw [← P.act_eq_iff, ← P.res_act, P.act_coord]

variable (Q : BigTorsor D G)

/-- Equivariant map between torsors. -/
@[ext]
structure Hom where
  app {X : D.Test} : P.obj X → Q.obj X
  natural {X Y : D.Test} (f : X ⟶ Y) (p) : app (P.res f p) = Q.res f (app p)
  eqvt {X : D.Test} (p : P.obj X) (g) : app (P.act p g) = Q.act (app p) g

/-- A global section (triviality). -/
def HasSection : Prop :=
  ∃ t : (X : D.Test) → P.obj X, ∀ {X Y : D.Test} (f : X ⟶ Y), P.res f (t Y) = t X

end BigTorsor
end OAI.NumberTheory.Langlands.FundamentalCurve.Large
