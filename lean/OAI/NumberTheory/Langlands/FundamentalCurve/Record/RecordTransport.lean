module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.Cartesian

/-!
# Statement API for coherence of records

We need to choose placements between chart palettes and induced maps of
presentations. Choices themselves cannot in general be made strictly
functorial. Their effect will be coherent up to *canonical comparison*.

We formulate the theorem as existence of `Transport`. It moves not just objects
but also arrows through any choices of records on source and target; taking
an identity arrow with two choices is how one gets a comparison.
The essential computation rule is `Transport.send_gen`: for a generator
and record choices forming a commuting square of row injections, transport
is again the evident generator.
-/

@[expose] public section

open CategoryTheory OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record

variable {k : Type} [CommRing k] {κ : Cardinal.{0}} {X Y Z : Chart κ (Aff k)}

namespace Chart

/-- For a given test, a choice of placement with its output. Allowing
propositionally equal outputs keeps the composition law free of casts. -/
structure Choice (s : Map X Y) (a : X.model.Test) where
  plan : s.Plan
  pt' : a.base ⟶ Y.obj
  eqn : pt a ≫ s.run plan = pt'

/-- Specifying a choice directly by its record. -/
def choice (s : Map X Y) (a : X.model.Test) (p : s.Plan) : Choice s a :=
  ⟨p, _, rfl⟩

namespace Choice

variable {s : Map X Y} {a b : X.model.Test}

/-- Test after placement. -/
def out (A : Choice s a) : Y.model.Test := test A.pt'

@[simp] theorem out_base (A : Choice s a) : A.out.base = a.base := rfl

/-- Identity placement. -/
def unit {u : Map X X} (hu : u = X.refl) (a : X.model.Test) : Choice u a where
  plan := (Placement.refl X.toRows).adjust (congrArg Map.token hu.symm)
  pt' := pt a
  eqn := by
    subst u
    change pt a ≫ X.act (Placement.refl _) = _
    rw [X.act_refl, Category.comp_id]

/-- Composite placement. -/
def composite {t : Map Y Z} {u : Map X Z} (h : Comp s t u)
    (A : Choice s a) (A' : Choice t A.out) : Choice u a where
  plan := (A.plan.thenPlace A'.plan).adjust h.token
  pt' := A'.pt'
  eqn := by rw [h.run, ← Category.assoc, A.eqn]; exact A'.eqn

/-- A commuting square of row moves gives a commuting square of points. -/
theorem square (A : Choice s a) (B : Choice s b)
    {p m} (h : pt a ≫ X.act m = p ≫ pt b)
    {n} (e : A.plan.thenPlace n = m.thenPlace B.plan) :
    pt A.out ≫ Y.act n = p ≫ pt B.out := by
  change A.pt' ≫ Y.act n = p ≫ B.pt'
  rw [← A.eqn, ← B.eqn, Category.assoc, ← s.run_post, e, s.run_pre,
    ← Category.assoc, h, Category.assoc]

end Choice
end Chart

open Chart

/-- Transport for one comparison of charts. -/
structure TransportOne (s : Map X Y) where
  plan : s.Plan
  send {a b} (A : Choice s a) (B : Choice s b) (f : a ⟶ b) : A.out ⟶ B.out
  base_send {a b} (A : Choice s a) (B : Choice s b) (f : a ⟶ b) :
    baseMap (send A B f) = baseMap f
  send_id {a} (A : Choice s a) : send A A (𝟙 _) = 𝟙 _
  send_comp {a b c} (A : Choice s a) (B : Choice s b) (C : Choice s c)
    (f : a ⟶ b) (g : b ⟶ c) :
    send A B f ≫ send B C g = send A C (f ≫ g)
  send_gen {a b} (A : Choice s a) (B : Choice s b)
    (p m h) {n} (e : A.plan.thenPlace n = m.thenPlace B.plan) :
    send A B (gen p m h) = gen (a := A.out) (b := B.out) p n (A.square B h e)

attribute [simp] TransportOne.base_send TransportOne.send_id

namespace TransportOne

variable {s : Map X Y}

/-- Default placement for the test. -/
def place (T : TransportOne s) (a : X.model.Test) : Choice s a := choice s a T.plan

/-- Induced map of presentations. -/
def push (T : TransportOne s) : DisplayMap X.model Y.model where
  data a := (T.place a).out.data
  map' {a b} f := T.send (T.place a) (T.place b) f
  map_id' _ := T.send_id _
  map_comp' _ _ := (T.send_comp ..).symm
  base_map' _ := T.base_send ..

end TransportOne

/-- Package of coherent comparisons for all charts at fixed ground ring and
row cardinal. -/
structure Transport (k : Type) [CommRing k] (κ : Cardinal.{0}) where
  one {X Y : Chart κ (Aff k)} (s : Map X Y) : TransportOne s
  unit {X : Chart κ (Aff k)} {s : Map X X} (e : s = X.refl)
    {a b : X.model.Test} (f : a ⟶ b) :
    (one s).send (Choice.unit e a) (Choice.unit e b) f = f
  compose {X Y Z : Chart κ (Aff k)} {s : Map X Y} {t : Map Y Z} {u : Map X Z}
    (e : Comp s t u)
    {a b} (A : Choice s a) (B : Choice s b)
    (A' : Choice t A.out) (B' : Choice t B.out)
    (f : a ⟶ b) :
    (one u).send (.composite e A A') (.composite e B B') f =
      (one t).send A' B' ((one s).send A B f)

end OAI.NumberTheory.Langlands.FundamentalCurve.Record
