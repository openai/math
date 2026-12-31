module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.API

/-! # Constellations: one isomorphism matching all orders, joints and slits -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation

open _root_.CategoryTheory _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union Supply PIT Emission Oriel ArithmeticIntersections Arith Solo Moray Wall Filigree KH

set_option autoImplicit false

-- Control projection defeq cost on nested categories
set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} [Serre.Available.{0}]
  {P : Pulp W} {I : Type} {s : Foyer P I}

variable (s) in
def Allowed (b : Ribbon P.out S) (y : ℚ) : Prop :=
  0 ≤ y ∧
    (y = 0 ∨ s.Beacon b ∨
      ∃ (ι : Type) (o : ι → Ribbon P.out S) (a : Finset ι), s.Pin o ∧ b = a.sup o)

variable {c : Seal.Mode} {w v : s.seed}

abbrev seedWidth (w : s.seed) := w.1.val.width
abbrev seedRate (w : s.seed) := rank (s.years.machine s.m) s.U w.1.val.box

def Match (i : s.ord c w ≅ s.ord c v) : Prop :=
  ∀ {b y}, Allowed s b y →
    ∀ {d X} (f : X ⟶ _), s.Rune b c w y d f ↔ s.Rune b c v y d (f ≫ i.hom)

variable (s c) in
/-- Comparing all records into the ordinary record. -/
structure Constellation : Prop where
  match_all {w v : s.seed} :
    seedWidth w = seedWidth v → seedRate w = seedRate v →
    ∃ i : s.ord c w ≅ s.ord c v, Match i
  rate_one {w : s.seed} : Oriel.Ordinary w → seedRate w = 1
  unique {w v b y d b' y' d' X Y} {f : X ⟶ s.ord c w} {g : Y ⟶ s.ord c v} :
    s.Rune b c w y d f → s.Rune b' c v y' d' g →
    ∀ {i j : X ⟶ Y}, i ≫ g = j ≫ g → i = j

variable {ι : Type} [Fintype ι] {o : ι → Ribbon P.out S} {b : Ribbon P.out S} {y : ℚ}
  {d : ℝ} {X Y : (s.V c).C.Obj}

lemma allowed_joint (q : s.Quest o) (hy : 0 ≤ y) :
    Allowed s (Finset.univ.sup o) y :=
  ⟨hy,.inr (.inr ⟨_,_,_,q.toPin,rfl⟩)⟩

lemma Match.same {i : s.ord c w ≅ s.ord c v} (hi : Match i)
    (q : s.Quest o) (h : Allowed s b y)
    {f : X ⟶ s.ord c w} {g : Y ⟶ s.ord c v}
    (hf : s.Rune b c w y d f) (hg : s.Rune b c v y d g) :
    Oriel.Same (f ≫ i.hom) g :=
  q.same ((hi h f).mp hf) hg

namespace Constellation

variable (k : Constellation s c)
include k

lemma ordinary (hw : Oriel.Ordinary w) (hv : Oriel.Ordinary v) (ew : seedWidth w = seedWidth v) :
    ∃ i : s.ord c w ≅ s.ord c v, Match i :=
  k.match_all ew ((k.rate_one hw).trans (k.rate_one hv).symm)

/-- The source isomorphisms over a fixed seed isomorphism
automatically match every factorization. -/
lemma square {X' Y' b' y' d'} {i : s.ord c w ≅ s.ord c v}
    {f : X ⟶ s.ord c w} {g : Y ⟶ s.ord c v}
    {f' : X' ⟶ s.ord c w} {g' : Y' ⟶ s.ord c v}
    (hf : s.Rune b c w y d f)
    (hg' : s.Rune b' c v y' d' g')
    {j : X ≅ Y} (h : f ≫ i.hom = j.hom ≫ g)
    {j' : X' ≅ Y'} (h' : f' ≫ i.hom = j'.hom ≫ g')
    {l : X ⟶ X'} (hl : l ≫ f' = f)
    {r : Y ⟶ Y'} (hr : r ≫ g' = g) :
    l ≫ j'.hom = j.hom ≫ r := by
  apply k.unique hf hg'
  rw [Category.assoc, ← h', ← Category.assoc, hl, Category.assoc, hr, h]

end Constellation

end OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation
