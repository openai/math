module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Pocket
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Mosaic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cross
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Stages

A stage presents its observation readings on the active pocket.
Static here refers to reading on that whole active category, not
just on passive arrows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S E : Ac.{0}} [Tensor S] {F : AF S E} {A : Active F}
variable {T : Store.{0}} (d : Stored T A) (r : T.Region)

namespace Pocket

open CategoryTheory.Langlands

abbrev Cap (B : S) := IsoA (passive d r B) (unit d r)

variable {d r} {B : S} (e : Cap d r B)

def fruit : IsoA (F B) (F (tUnit S)) := (forget d r).iso e

def dropOne (X : S) : IsoA (F (B ⊗ₒ X)) (F X) :=
  (F.iso (tBraid B X)).trans <|
  (A.wlIso X (fruit e)).trans (F.iso (tRUnit X))

lemma dropOne_hom (X : S) :
    (dropOne e X).hom = F.map (tBraid B X).hom ≫ₐ A.wl X (fruit e).hom ≫ₐ
      F.map (tRUnit X).hom := rfl

def dropAll : AI ((tLeft B).seq F) F where
  app := dropOne e
  natural {X Y} f := by
    change F.map (B ◁ₐ f) ≫ₐ _ = _
    rw [dropOne_hom, dropOne_hom, ← Mor.seq_assoc, ← F.map_seq, tBraid_nat,
      F.map_seq, Mor.seq_assoc,
      ← Mor.seq_assoc (F.map (f ▷ₐ B)), ← A.wl_natural, Mor.seq_assoc,
      ← F.map_seq, tRUnit_nat, F.map_seq, Mor.seq_assoc, Mor.seq_assoc]

theorem drop_cross (X Y : S) :
    F.map (cross B X Y).hom ≫ₐ A.wl X (dropOne e Y).hom = (dropOne e (X ⊗ₒ Y)).hom := by
  rw [dropOne_hom, dropOne_hom, A.wl_seq, A.wl_seq,
    A.wl_passive, A.wl_passive, ← Mor.seq_assoc, ← F.map_seq, cross_braid,
    F.map_seq, Mor.seq_assoc,
    ← Mor.seq_assoc (F.map (tAssoc _ _ _).hom), ← A.wl_assoc,
    Mor.seq_assoc, ← F.map_seq, tAssoc_tRUnit]

def package {X Y : S} (z : IsoA (F X) (F Y)) (h : d.Supports r z.hom) :
    IsoA (passive d r X) (passive d r Y) where
  hom := ⟨_,h⟩
  inv := ⟨_,h.inv⟩
  hom_inv := Subtype.ext z.hom_inv
  inv_hom := Subtype.ext z.inv_hom

def peel (X : S) : IsoA (passive d r (B ⊗ₒ X)) (passive d r X) :=
  package (dropOne e X) <| by
    rw [dropOne_hom]
    have s : d.Supports r (fruit e).hom := e.hom.2
    exact (d.supports_passive ..).seq ((s.wl _).seq (d.supports_passive ..))

end Pocket

universe u

/-- Workspace static data on indexing set `I`. -/
structure Stage (C : TriCat.{0}) (I : Type u) where
  cast : AF (Pocket d r) C.ac
  view : I → AF C.ac E
  wire : I → S
  read (i : I) : AI (Pocket.left d r (wire i)) (cast.seq (view i))

namespace Stage

variable {d r} {C : TriCat.{0}} {I : Type u} (x : Stage d r C I)

open Pocket

abbrev seed := x.cast (unit d r)

abbrev w := (passive d r).seq x.cast

abbrev run (i : I) (a : S) : IsoA (F (x.wire i ⊗ₒ a)) (x.view i (x.w a)) :=
  (x.read i).app (passive d r a)

def bus (i : I) :
    AI ((tLeft (x.wire i)).seq F) (x.w.seq (x.view i)) where
  app := x.run i
  natural f := by
    change F.map (_ ◁ₐ f) ≫ₐ _ = _
    rw [← A.wl_passive]
    exact (x.read i).natural ((passive d r).map f)

section
variable [Abel S] [Measured S] [Abel E] [Measured E]

abbrev Peels (d : Stored T A) (r : T.Region) : Prop :=
  ∀ B : S, len S B = 1 → Nonempty (Cap d r B)

def hall (p : Peels d r) : Hall S where
  cat := C
  coeff := E
  real := F
  w := x.w
  insert B a h := x.cast.iso (peel (p B h).some a)
  ix := I
  atom i := ⟨x.view i,x.wire i,x.bus i⟩

theorem adapted (p : Peels d r) (scale : F.Scales 1)
    (pos : ∀ i a, Above (x.view i) 0 (C.unpack (x.w a)) ∧
      Below (x.view i) 0 (C.unpack (x.w a))) :
    (x.hall p).Adapted where
  scale := scale
  pos := pos
  drops B hb := by
    let e := (p B hb).some
    refine ⟨dropAll e, fun i a => ?_⟩
    change I at i
    let f := (peel e a).hom
    change F.map (cross B (x.wire i) a).hom ≫ₐ
      ((x.read i).app (passive d r _)).hom ≫ₐ (x.cast.seq (x.view i)).map f =
      (dropOne e _).hom ≫ₐ ((x.read i).app (passive d r _)).hom
    erw [← (x.read i).natural f, ← Mor.seq_assoc]
    exact congrArg (· ≫ₐ _) (drop_cross e (x.wire i) a)

end

/-- Reading the naked seed. -/
def first (i : I) : IsoA (F (x.wire i)) (x.view i x.seed) :=
  (F.iso (tRUnit _)).symm.trans (x.run i (tUnit S))

variable {J : Type*} {D : TriCat.{0}} (y : Stage d r D J)

set_option backward.isDefEq.respectTransparency.types false in
theorem wire_formula {i : I} {j : J}
    (t : AT (x.cast.seq (x.view i)) (y.cast.seq (y.view j)))
    (δ : Mor (F (x.wire i)) (F (y.wire j)))
    (h : (x.first i).hom ≫ₐ t.app (unit d r) = δ ≫ₐ (y.first j).hom)
    (br : T.Bank r) (g : Generates (F (tUnit S))) (a : S) :
    (x.run i a).hom ≫ₐ t.app (passive d r a) = A.wr δ a ≫ₐ (y.run j a).hom := by
  let u := (x.read i).hom.seq (t.seq (y.read j).inv)
  have eq : atUnit d r u = δ := by
    have m := congrArg (· ≫ₐ (y.first j).inv) h
    rw [Mor.seq_assoc δ, (y.first j).hom_inv, Mor.seq_aid] at m
    simp only [first, IsoA.trans_hom, IsoA.trans_inv, Mor.seq_assoc] at m
    unfold atUnit
    change _ ≫ₐ ((x.run i _).hom ≫ₐ _ ≫ₐ (y.run j _).inv) ≫ₐ _ = _
    simp only [Mor.seq_assoc]
    exact m
  have w : (x.run i a).hom ≫ₐ t.app (passive d r a) ≫ₐ (y.run j a).inv = A.wr δ a := by
    rw [← eq]
    exact whisk_id d r br g u _
  erw [← w, Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

theorem edge [Abel S] [Measured S] [Abel E] [Measured E]
    (p : Peels d r) (br : T.Bank r) (g : Generates (F (tUnit S))) {i j : I}
    (f : Mor (x.wire i) (x.wire j)) (t : AT (x.view i) (x.view j))
    (h : (x.first i).hom ≫ₐ t.app x.seed = F.map f ≫ₐ (x.first j).hom) :
    Bus.Edge ((x.hall p).bus i) ((x.hall p).bus j) f t := by
  intro a
  have m := x.wire_formula x (t.pre x.cast) (F.map f) h br g a
  rw [A.wr_passive] at m
  exact m

end Stage
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
