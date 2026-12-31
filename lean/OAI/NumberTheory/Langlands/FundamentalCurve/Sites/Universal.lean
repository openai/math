module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.TransLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Locally
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Torsors, universality and simple connectivity

Statements used throughout FC:rec, over, standard. Groups being classified (including
the universal group) are in the small universe like affine tests and chart rings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

/-- A right [G]-torsor: a sheaf with right [G]-action, free and transitive on pairs
of sections and locally inhabited. -/
structure Torsor (D : Display k) (G : Type) [Group G] [TopologicalSpace G]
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

namespace Torsor

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (P : Torsor D G)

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

/-- Presentation of P by transport T. -/
@[ext]
structure Frame (T : TransLaw D G) where
  val (X : D.Test) : P.obj X
  natural {X Y : D.Test} (f : X ⟶ Y) :
    P.res f (val Y) = P.act (val X) (T.trans f)


end Torsor

/-- A transport is universal if
* the sections associated to any continuous action on a metrizable space are
  precisely the constant fixed points, uniquely, and
* every torsor for a metrizable group comes by pushforward.

The first clause gives full faithfulness in classification of torsors and bundles.
Uniqueness of the constant even among non-fixed values also follows, since the
first clause for trivial actions excludes an entirely empty site. -/
structure Universal {K : Type} [Group K] [TopologicalSpace K] (T : TransLaw D K) : Prop where
  fixed {M : Type} [TopologicalSpace M] [MetrizableSpace M] (A : ActOn K M)
      (s : T.Section A) : ∃! m, (∀ g, A.ap g m = m) ∧ (∀ X x, s.val X x = m)
  versal {G : Type} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [MetrizableSpace G] (P : Torsor D G) :
    ∃ φ : K →ₜ* G, Nonempty (P.Frame (T.push φ))

/-- Simple connectivity, in the sense of FC:rec:simple. -/
structure SimpleSite (D : Display k) : Prop where
  constant {M : Type} [TopologicalSpace M] [MetrizableSpace M]
      (s : (X : D.Test) → C(X.base.space, M))
      (natural : ∀ {X Y : D.Test} (f : X ⟶ Y) x, s Y (locMap f x) = s X x) :
    ∃! m, ∀ X x, s X x = m
  section_exists {G : Type} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [MetrizableSpace G] (P : Torsor D G) :
    ∃ s : (X : D.Test) → P.obj X, ∀ {X Y : D.Test} (f : X ⟶ Y), P.res f (s Y) = s X

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
