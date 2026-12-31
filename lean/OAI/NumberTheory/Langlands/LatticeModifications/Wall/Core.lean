module

public import OAI.NumberTheory.Langlands.AG.SpaceBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
public import OAI.NumberTheory.Langlands.LatticeModifications.Ring
public import OAI.NumberTheory.Langlands.AG.PerfectionCore
public import Mathlib.RingTheory.WittVector.Teichmuller

/-! # Perfect coordinate and Witt jets -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG

namespace Ground

variable (G : Ground)

abbrev Alg := CommAlgCat.{0} G.k

abbrev Coord (A : G.Alg) := core G.p A

/-- Perfect affine line. -/
def line : Space G.k where
  obj A := G.Coord A
  map f := core.map G.p f
  map_id _ := by rw [core.map_id]; rfl
  map_comp _ _ _ := by rw [core.map_comp]; rfl

variable (l : ℕ∞) {A B C : G.Alg}

abbrev Jet (A : G.Alg) := JetRing G.p l (G.Coord A)

def jetMap (f : A ⟶ B) : G.Jet l A →+* G.Jet l B :=
  JetRing.map (core.map G.p f).hom.toRingHom

@[simp] lemma jetMap_id : G.jetMap l (𝟙 A) = .id _ := by
  rw [jetMap, core.map_id]; exact JetRing.map_id

lemma jetMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    G.jetMap l (f ≫ g) = (G.jetMap l g).comp (G.jetMap l f) := by
  rw [jetMap, core.map_comp]
  exact JetRing.map_comp (core.map G.p f).hom.toRingHom (core.map G.p g).hom.toRingHom


def tag (q : G.Coord A) : G.Jet l A :=
  JetRing.of (G.p - WittVector.teichmuller G.p q)

lemma map_tag (f : A ⟶ B) (q) :
    G.jetMap l f (G.tag l q) = G.tag l (G.line.map f q) := by
  rw [tag, jetMap, JetRing.map_of, map_sub, map_natCast]
  simp [tag, line]

def twist (A : G.Alg) : G.Jet l A →+* G.Jet l A :=
  JetRing.map (pfrob _ G.p)

lemma map_twist (f : A ⟶ B) :
    (G.jetMap l f).comp (G.twist l A) = (G.twist l B).comp (G.jetMap l f) := by
  simp only [twist, jetMap, ← JetRing.map_comp]
  congr 1
  exact RingHom.ext fun x => map_pow (core.map G.p f).hom x _

variable {l} {m : ℕ∞}

lemma lower_map (f : A ⟶ B) (h : m ≤ l) :
    (JetRing.lower h).comp (G.jetMap l f) = (G.jetMap m f).comp (JetRing.lower h) :=
  RingHom.ext fun _ => JetRing.lower_map ..

lemma lower_twist (h : m ≤ l) :
    (JetRing.lower h).comp (G.twist l A) = (G.twist m A).comp (JetRing.lower h) :=
  RingHom.ext fun _ => JetRing.lower_map ..

lemma lower_tag (h : m ≤ l) (q : G.Coord A) :
    JetRing.lower h (G.tag l q) = G.tag m q := JetRing.lower_of ..

end Ground


namespace Shape

variable {R : Roster} (S : Shape R) {A : R.Alg}

/-- Input parameters `q` for standard tags `p-[q]`. -/
def inputs : Space R.k where
  obj A := S.Panel → R.Coord A
  map f q i := R.line.map f (q i)
  map_id _ := funext fun _ => R.line.map_id _
  map_comp _ _ _ := funext fun _ => R.line.map_comp ..

instance : Zero (S.inputs A) := ⟨fun _ => 0⟩

lemma map_input_zero {B : R.Alg} (f : A ⟶ B) : S.inputs.map f 0 = 0 :=
  funext fun _ => map_zero (core.map R.p f).hom

def tags (l : ℕ∞) (q : S.inputs A) : S.Panel → R.Jet l A :=
  fun i => R.tag l (q i)

end Shape

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
