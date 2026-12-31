module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatSpace
public import OAI.NumberTheory.Langlands.LatticeModifications.StepsBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsStep
public import OAI.NumberTheory.Langlands.AG.Generated

/-!
# Modification relation on lattice spaces

Defined by the expected relation over perfect tests and generating a
saturated subspace. The fact that it restricts to the expected relation
on perfect tests is proved separately.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}

namespace Step
variable {X Y : Type}

/-- Lift a family of rank-r down relations to steps. -/
structure Rel (D : ℕ → X → X → Prop) (s : Step n E) (x y : E → X) : Prop where
  active : if s.down then D s.rank (x s.factor) (y s.factor)
           else D s.rank (y s.factor) (x s.factor)
  inactive : ∀ i ≠ s.factor, x i = y i

variable {D : ℕ → X → X → Prop} {s : Step n E} {x y : E → X}

lemma Rel.rev (h : Rel D s x y) : Rel D s.rev y x := by
  refine ⟨?_, fun i hi => (h.inactive i hi).symm⟩
  cases hs : s.down <;> simpa [hs] using h.active

lemma Rel.down (h : Rel D s x y) (hs : s.down = true) :
    D s.rank (x s.factor) (y s.factor) := by simpa [hs] using h.active

lemma Rel.up (h : Rel D s x y) (hs : s.down = false) :
    D s.rank (y s.factor) (x s.factor) := by simpa [hs] using h.active

lemma Rel.map (h : Rel D s x y) {D' : ℕ → Y → Y → Prop} (f : E → X → Y)
    (hf : ∀ r i a b, D r a b → D' r (f i a) (f i b)) :
    Rel D' s (fun i => f i (x i)) (fun i => f i (y i)) := by
  refine ⟨?_, fun i hi => congrArg (f i) (h.inactive i hi)⟩
  cases hs : s.down
  · exact hf _ _ _ _ (h.up hs)
  · exact hf _ _ _ _ (h.down hs)

lemma Rel.reindex (h : Rel D s x y) {E' : Type} (e : E ≃ E') :
    Rel D (s.map e) (x ∘ e.symm) (y ∘ e.symm) := by
  refine ⟨by simpa using h.active, ?_⟩
  rintro i
  obtain ⟨i, rfl⟩ := e.surjective i
  simpa using h.inactive i

end Step

section
variable {R : Type} [CommRing R]

/-- Elementary modification of specified rank. -/
abbrev Lat.Down (r : ℕ) (L M : Lat p n R) :=
  IsModification (p : WittVector p R) WittVector.constantCoeff r L.sub M.sub

/-- Modification step on tuples. -/
abbrev Lats.Edge (s : Step n E) (x y : Lats p n E R) :=
  Step.Rel Lat.Down s x y

end

namespace lat

variable (p k n) in
/-- Elementary modification relation, as a subspace. -/
def modification (r : ℕ) : Subsp (lat p k n ×ₛ lat p k n) :=
  perfectGen p (fun {A} _ x => ∃ L M : Lat p n A,
    Lat.Down r L M ∧ L.pt = x.1 ∧ M.pt = x.2)

/-- Elementary modification relation. -/
def Down (r : ℕ) (L M : lat p k n A) : Prop :=
  (modification p k n r).mem (L, M)

lemma Down.map {L M : lat p k n A} {r : ℕ} (h : Down r L M) (φ : A ⟶ B) :
    Down r ((lat p k n).map φ L) ((lat p k n).map φ M) :=
  (modification p k n r).map φ h

end lat

/-- Modification step on lattice spaces. -/
abbrev latSpace.Edge (s : Step n E) (x y : latSpace p k n E A) :=
  Step.Rel lat.Down s x y

lemma latSpace.mapEdge {s : Step n E} {x y : latSpace p k n E A}
    (φ : A ⟶ B) (h : Edge s x y) :
    Edge s ((latSpace p k n E).map φ x) ((latSpace p k n E).map φ y) :=
  h.map (fun _ => (lat p k n).map φ) (fun _ _ _ _ h => h.map φ)

variable [PerfectRing A p]

lemma Lat.Down.pt {L M : Lat p n A} {r : ℕ} (h : Lat.Down r L M) :
    lat.Down r L.pt M.pt := by
  apply perfectGen_mem
  exact ⟨L, M, h, rfl, rfl⟩

lemma Lats.Edge.pt {s : Step n E} {x y : Lats p n E A} (h : Lats.Edge s x y) :
    latSpace.Edge s x.pt y.pt :=
  h.map (fun _ => Lat.pt) (fun _ _ _ _ h => h.pt)

end OAI.NumberTheory.Langlands.LatticeModifications
