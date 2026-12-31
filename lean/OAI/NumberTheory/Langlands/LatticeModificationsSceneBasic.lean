module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
public import OAI.NumberTheory.Langlands.DG.DMap.DMap
import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
public import OAI.NumberTheory.Langlands.DG.QuiverRep
public import OAI.NumberTheory.Langlands.DG.DMapH

/-! # Scenes: generators evaluated in a venue -/

@[expose] public section

noncomputable section



namespace OAI.NumberTheory.Langlands.DG

theorem DGCat.Obj.sketch_comp {C : DGCat.{0}} {D : DGCat} (F : Enh C D)
    {G : Graph} (X : Diag G.shape C) :
    (F.comp X).sketch = X.sketch.post F.h := by
  unfold sketch Graph.Rep.post
  simp only [comp_arm]
  rfl

end OAI.NumberTheory.Langlands.DG

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory DG

/-- A free quiver diagram in a priced tester. -/
structure Scene {ι : Type} (L : Lab ι) where
  house : L.Venue
  seed : Graph
  eval : seed.Rep house.C.Obj

namespace Scene

variable {ι : Type} {L : Lab ι} (A : Scene L)

/-- The multiverse of all prices in the tube is sealed jointly. -/
@[instance_reducible]
def base : SealBase where
  T := A.house.C
  K := A.seed.shape
  eval := A.eval.diag
  I := L.tube
  price z := A.house.P.price z

/-- Completeness requirement (always require full prices on the house). -/
def Ready : Prop := ∀ ⦃z⦄, z ∈ L.tube → (A.house.P.price z).Complete

/-- A point of the tube. -/
theorem tube_nonempty (L : Lab ι) : L.tube.Nonempty := by
  obtain ⟨y,h⟩ := L.exists_pos
  exact ⟨fun i => ⟨0, y i⟩, h⟩

variable (m : Seal.Mode)

def «seal» : Seal A.base := A.base.envelope m

open Classical in
/-- Sealed venue. -/
@[instance_reducible]
def sec : L.Venue where
  C := (A.seal m).S
  P := {
    price := fun z => (A.seal m).price <|
      if h : z ∈ L.tube then ⟨z,h⟩ else ⟨_,(tube_nonempty L).choose_spec⟩
    χ := fun X => A.house.P.χ ((A.seal m).test.ob X) }

theorem price_eq {z} (hz : z ∈ L.tube) :
    (A.sec m).P.price z = (A.seal m).price ⟨z,hz⟩ := by simp [sec,hz]


/-- The generating diagram. -/
def gen : A.seed.Rep (A.sec m).C.Obj :=
  DGCat.Obj.sketch (G := A.seed) (A.seal m).gen

def test : Enh (A.sec m).C A.house.C := (A.seal m).test

def see : (A.sec m).C ⟶ A.house.C := DMap.mk (A.test m)

variable {A} [SealLaw]

theorem Ready.spec (h : A.Ready) : (A.seal m).Spec m :=
  A.base.spec fun z => ⟨fun _ => (h z.2).directComplete, fun _ => (h z.2).inverseComplete⟩

theorem Ready.complete (h : A.Ready) {z} (hz : z ∈ L.tube) :
    m.Complete ((A.sec m).P.price z) := by
  rw [A.price_eq m hz]
  exact (h.spec m).complete _

theorem Ready.display (h : A.Ready) {z} (hz : z ∈ L.tube) :
    ((A.sec m).P.price z).Display (A.house.P.price z) (A.test m).h := by
  rw [A.price_eq m hz]
  exact (h.spec m).display ⟨_,hz⟩

theorem Ready.comp (h : A.Ready) :
    Nonempty ((A.gen m).post (A.test m).h ≅ A.eval) := by
  let X : Diag A.seed.shape (A.sec m).C := (A.seal m).gen
  obtain ⟨i⟩ : Nonempty ((A.test m).comp X ≅ A.eval.diag) := (h.spec m).agreement
  refine ⟨?_ ≪≫ (A.seed.sketch _).mapIso i ≪≫ eqToIso A.eval.sketch_diag⟩
  exact eqToIso ((A.test m).sketch_comp X).symm

theorem Ready.comp_see (h : A.Ready) :
    Nonempty ((A.gen m).post (A.see m).h ≅ A.eval) :=
  (h.comp m).map fun i => (A.gen m).postIso (DMap.hMk _) ≪≫ i

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.DG.DMap

open CategoryTheory

instance (A B : DGCat.{0}) [Stable B] : Nonempty (A ⟶ B) :=
  (Stable.zero (C := A.bar ⤇ B)).nonempty.map mk

end OAI.NumberTheory.Langlands.DG.DMap

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG
variable {ι : Type} {L : Lab ι} (A : Scene L) (m : Seal.Mode)
variable {D : DGCat.{0}} [Stable D]

/-- An arrow of sections realizes the given assignment in the given prices
with the given scaling factor. -/
structure At (p : (ι → ℂ) → Price D.triCat) (g : A.seed.Rep D.Obj) (r : ℝ)
    (F : (A.sec m).C ⟶ D) : Prop where
  gen : Nonempty ((A.gen m).post F.h ≅ g)
  shows ⦃z⦄ : z ∈ L.tube → F.Shows ((A.sec m).P.price z) (p z) r

/-- Transfer arrow to the indicated prices, assigning generators as given
(total choice; valid under an agreement criterion). -/
def go (p : (ι → ℂ) → Price D.triCat) (g : A.seed.Rep D.Obj) : (A.sec m).C ⟶ D :=
  Classical.epsilon fun F => ∃ r, A.At m p g r F

/-- Agreement criterion via common display. -/
def Match (m : Seal.Mode) (p : (ι → ℂ) → Price D.triCat) (g : A.seed.Rep D.Obj) (r : ℝ) : Prop :=
  ∃ (C : DGCat.{0}) (_ : Stable C) (q : (ι → ℂ) → Price C.triCat)
      (f : A.house.C ⟶ C) (d : D ⟶ C) (s : ℝ),
    (∀ ⦃z⦄, z ∈ L.tube → m.Complete (q z)) ∧
    Nonempty (A.eval.post f.h ≅ g.post d.h) ∧
    (∀ ⦃z⦄, z ∈ L.tube → f.Shows (A.house.P.price z) (q z) (r * s)) ∧
    (∀ ⦃z⦄, z ∈ L.tube → d.Shows (p z) (q z) s)

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
