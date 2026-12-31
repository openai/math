module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Raster
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cross
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Comparison buses

Realization comparison for the seed viewed at a label. We give
the sum operation to use on comparisons, and an insertion
criterion stable under sums. Indeed the station condition on
insertions alone would not evidently sum, as mixed cuts
need to be preserved too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
variable {E : Ac.{0}}

/-- Type of comparison data. -/
abbrev Bus (b : Base S) (real : AF S E) (X : S) (v : AF b.cat.ac E) :=
  AI ((tLeft X).seq real) (b.w.seq v)

namespace Bus

variable {b : Base S} {r : AF S E}

section
variable {X : S} {v : AF b.cat.ac E} (c : Bus b r X v)
variable {Y : S} {w : AF b.cat.ac E}

def Edge (d : Bus b r Y w) (f : Mor X Y) (e : AT v w) : Prop :=
  ∀ a : S, (c.app a).hom ≫ₐ e.app (b.w a) = r.map (f ▷ₐ a) ≫ₐ (d.app a).hom

def Drops (B : S) (hB : len S B = 1) (drop : AI ((tLeft B).seq r) r) : Prop :=
  ∀ a : S, r.map (cross B X a).hom ≫ₐ (c.app _).hom ≫ₐ v.map (b.insert B a hB).hom =
    (drop.app _).hom ≫ₐ (c.app a).hom


theorem Drops.insert [Abel E] {B : S} {hB : len S B = 1} {drop}
    (h : Drops c B hB drop) (hr : r.Exact) {a : S} (U : Sb (X ⊗ₒ a)) :
    ((c.app _).hom ≫ₐ v.map (b.insert B a hB).hom ≫ₐ (c.app _).inv).push
      (r.sub (amp B U)) = r.sub U := by
  rw [amp, hr.sub_push, ← hr.rightExact.seq_sub, ← Mor.seq_push,
    ← Mor.seq_assoc (c.app _).hom, ← Mor.seq_assoc, h,
    Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid, AI.push_sub]

end

variable {I : Type*} [Finite I] {X : I → S} {v : I → AF b.cat.ac E}
variable (c : ∀ i, Bus b r (X i) (v i))

def block (a : S) :
    IsoA (r (bipro X ⊗ₒ a)) (bipro fun i => v i (b.w a)) :=
  (((tRight a).seq r).biproIso X).trans (bipro.iso fun i => (c i).app a)

lemma incl_block (a : S) (i : I) :
    r.map (bipro.incl X i ▷ₐ a) ≫ₐ (block c a).hom =
      ((c i).app a).hom ≫ₐ bipro.incl (fun i => v i (b.w a)) i := by
  unfold block
  rw [IsoA.trans_hom]
  change ((tRight a).seq r).map (bipro.incl X i) ≫ₐ _ = _
  rw [AF.incl_biproIso_hom_seq, bipro.iso_hom, bipro.incl_map]


lemma block_natural {a a' : S} (f : Mor a a') :
    r.map (bipro X ◁ₐ f) ≫ₐ (block c a').hom =
      (block c a).hom ≫ₐ bipro.map (fun i => (v i).map (b.w.map f)) := by
  apply (((tRight a).seq r).mapBipro (biproData X)).ext_out
  intro i
  change r.map (bipro.incl X i ▷ₐ a) ≫ₐ _ = r.map (bipro.incl X i ▷ₐ a) ≫ₐ _
  rw [← Mor.seq_assoc, ← AF.map_seq, wr_seq_wl, ← wl_seq_wr, AF.map_seq, Mor.seq_assoc,
    incl_block, raₐ% incl_block, bipro.incl_map]
  exact (raₐ% (c i).natural f) _

def sum : Bus b r (bipro X) (sumAF v) := ⟨block c, block_natural c⟩


theorem drops_sum {B : S} {hB : len S B = 1} {drop}
    (h : ∀ i, Drops (c i) B hB drop) :
    Drops (sum c) B hB drop := by
  intro a
  let w := (b.insert B a hB).hom
  change r.map _ ≫ₐ (block c _).hom ≫ₐ bipro.map (fun i => (v i).map w) =
    (drop.app _).hom ≫ₐ (block c _).hom
  apply (((tRight a).seq ((tLeft B).seq r)).mapBipro (biproData X)).ext_out
  intro i
  have swap := cross_nat (aid B) (bipro.incl X i) (aid a)
  rw [tMap_aid] at swap
  have nat : r.map (B ◁ₐ (bipro.incl X i ▷ₐ a)) ≫ₐ (drop.app _).hom =
      (drop.app _).hom ≫ₐ r.map (bipro.incl X i ▷ₐ a) := drop.natural _
  change r.map (B ◁ₐ (bipro.incl X i ▷ₐ a)) ≫ₐ _ =
    r.map (B ◁ₐ (bipro.incl X i ▷ₐ a)) ≫ₐ _
  rw [← Mor.seq_assoc, ← AF.map_seq, swap, AF.map_seq, Mor.seq_assoc,
    raₐ% incl_block, bipro.incl_map, raₐ% nat, incl_block]
  exact (raₐ% h i a) _


variable {J : Type*} [Finite J] {Y : J → S} {w : J → AF b.cat.ac E}

theorem edge_sum (d : ∀ j, Bus b r (Y j) (w j))
    (f : ∀ j i, Mor (X i) (Y j)) (e : ∀ j i, AT (v i) (w j))
    (h : ∀ j i, Edge (c i) (d j) (f j i) (e j i)) :
    Edge (sum c) (sum d) (bipro.matrix f) (matrixAT e) := by
  intro a
  let T := (tRight a).seq r
  change (block c a).hom ≫ₐ bipro.matrix (fun j i => (e j i).app (b.w a)) =
    T.map (bipro.matrix f) ≫ₐ (block d a).hom
  simp only [block, IsoA.trans_hom, bipro.iso_hom, Mor.seq_assoc]
  rw [raₐ% T.biproIso_matrix]
  exact congrArg (_ ≫ₐ ·) (matrix_natural _ _ _ _ (fun j i => (h j i a).symm)).symm

end Bus
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
