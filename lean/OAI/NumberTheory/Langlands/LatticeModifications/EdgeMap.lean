module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chain
import OAI.NumberTheory.Langlands.LatticeModifications.StepBC

/-! # Base change on chains over perfect rings -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}
variable {u v w : List (Step n E)} {X : Space k}

section

variable {R S : Type} [CommRing R] [CommRing S] [ZeroCast S p] [PerfectRing S p]

lemma Lat.Down.map {L M : Lat p n R} {r} (h : Lat.Down r L M) (f : R →+* S) :
    Lat.Down r (L.map f) (M.map f) := by
  have hl : ∀ x ∈ L.sub, Lat.mapVec f x ∈ (L.map f).sub :=
    fun _ hx => mem_spanMap hx
  exact h.baseChange (τ := f) rfl (map_natCast _ p) hl (L.isBC_baseMap f)

lemma Lats.Edge.baseChange {x y : Lats p n E R} {s} (h : Lats.Edge s x y) (f : R →+* S) :
    Lats.Edge s (x.map f) (y.map f) :=
  h.map (fun _ => Lat.map f) (fun _ _ _ _ h => Lat.Down.map h f)

def Chain.baseChange (f : R →+* S) (x : Chain p w R) : Chain p w S :=
  x.map (Lats.map f) (fun _ _ _ h => Lats.Edge.baseChange h f)

@[simp] lemma Chain.baseChange_src (f : R →+* S) (x : Chain p w R) :
    (x.baseChange f).src = x.src.map f := rfl

@[simp] lemma Chain.baseChange_tgt (f : R →+* S) (x : Chain p w R) :
    (x.baseChange f).tgt = x.tgt.map f := rfl

@[simp] lemma Chain.baseChange_v (f : R →+* S) (x : Chain p w R) (i : ℕ) :
    (x.baseChange f).v i = (x.v i).map f := rfl

end

lemma Chain.pt_baseChange [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (x : Chain p w A) :
    (x.baseChange φ.hom.toRingHom).pt = (chain p k w).map φ x.pt :=
  Path.ext fun _ => Lats.pt_map φ _

end OAI.NumberTheory.Langlands.LatticeModifications
