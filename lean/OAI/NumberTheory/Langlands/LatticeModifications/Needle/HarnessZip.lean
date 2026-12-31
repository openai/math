module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Key
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Key.Harness
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Weave.Entwine
import OAI.CategoryTheory.Langlands.TensorInterchange
import OAI.NumberTheory.Langlands.DustStack

/-!
# Compatibility with multiplication
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open CategoryTheory.Langlands

open scoped Ac
open Dust


variable {α : Type} [DecidableEq α] {K : Ac.{0}} [Tensor K]

private lemma transmit {A B C X Y Z : K} {p : Mor (X ⊗ₒ Y) Z}
    (f : Mor (A ⊗ₒ B) C) (e : Mor X X) (e' : Mor Z Z)
    (h : e ▷ₐ Y ≫ₐ p = p ≫ₐ e') :
    let m := (tInterchange ..).hom ≫ₐ f ⊗ₐ p
    m ≫ₐ C ◁ₐ e' = (A ◁ₐ e) ▷ₐ _ ≫ₐ m := by
  dsimp only
  have bypass := tInterchange_nat (aid A) e (aid B) (aid Y)
  simp only [tMap_aid] at bypass
  rw [Mor.seq_assoc, tMap_seq_tMap, Mor.seq_aid, ← h]
  symm
  rw [← Mor.seq_assoc,bypass,Mor.seq_assoc,tMap_seq_tMap,Mor.aid_seq]

variable {w : Weave K α} {k : Key w.toMill} {F : Finset α} {c d e : Cell α}
    (hk : k.Good F)
    (sol : ∀ ⦃c : Cell α⦄, c.Fits F → w.inc c ≫ₐ k.test c = 0)
include hk sol

private theorem left (j : Join c d e) (fit : e.Fits F) (a : Pair e.G) (h : a.j ∈ c.G) :
    (w.inc c ⊗ₐ w.inc d ≫ₐ w.zip c d e) ≫ₐ k.watch e a = 0 := by
  rw [Key.watch_zero]
  have fix := Key.watch_zero.mp ((Key.test_zero.mp (sol (j.leftCell fit))).2
    ⟨_, _, _, a.mates.res h⟩)
  change w.inc c ≫ₐ bipro.proj _ (a.lo.res _) ≫ₐ k.select _ _ a.j = _ at fix
  have mul : w.mul c d e ≫ₐ k.select e.A e.G a.j =
      k.select c.A c.G a.j ▷ₐ _ ≫ₐ w.mul c d e :=
    transmit _ _ _ (hk.move j.dust fit.grains h).e
  erw [Mor.seq_assoc,Mor.seq_assoc,← Mor.seq_assoc (w.zip ..),Mill.zip_proj,
       Mor.seq_assoc (tMap _ _),mul]
  erw [← Mor.seq_assoc,← Mor.seq_assoc,tMap_seq_tMap,tMap_seq_tMap,Mor.seq_aid,Mor.seq_assoc (w.inc c), fix,
    ← Mor.seq_assoc (w.inc c ⊗ₐ w.inc d),tMap_seq_tMap]
  rfl

variable (cy : w.Cycles F)
include cy

private theorem product (j : Join c d e) (fit : e.Fits F) :
    (w.inc c ⊗ₐ w.inc d ≫ₐ w.zip c d e) ≫ₐ k.test e = 0 := by
  refine Key.test_zero.mpr ⟨cy.product j fit,fun a => ?_⟩
  have mem : a.j ∈ c.G ∪ d.G := j.dust.eq.symm ▸ a.mates.mem
  rcases Finset.mem_union.mp mem with h|h
  · exact left hk sol j fit _ h
  rw [cy.toValid.zip_braid j fit,← Mor.seq_assoc,tBraid_nat,Mor.seq_assoc,Mor.seq_assoc]
  erw [← Mor.seq_assoc (tMap _ _),left hk sol j.swapCells fit a h,Mor.seq_zero]


lemma harness (factor : ∀ ⦃c : Cell α⦄, c.Fits F →
    ∀ {X} (f : Mor X (w.cell c).col), f ≫ₐ k.test c = 0 →
      f ≫ₐ w.retract c ≫ₐ w.inc c = f) : Strict w k F where
  good := hk
  solves h := sol h
  factor h := factor h
  valid := {
    toCycles := cy
    plain := by
      intro A h
      have fit : (Cell.mk A ∅).Fits F :=
        ⟨h, Finset.empty_subset _, fun hi => (Finset.notMem_empty _ hi).elim⟩
      rw [← Mor.aid_seq (w.retract _ ≫ₐ _)]
      apply factor fit
      refine Key.test_zero.mpr ⟨?_,?_⟩
      · exact bipro.ext_in fun p => (Finset.notMem_empty _ p.mates.mem).elim
      · exact fun p => (Finset.notMem_empty _ p.mates.mem).elim
    compat := by
      intro c d e j fit s
      unfold Weave.coord
      erw [Weave.mult_zip, Mor.seq_assoc, ← Mor.seq_assoc (w.retract _),
        ← Mor.seq_assoc, factor fit _ (product hk sol cy j fit), Mor.seq_assoc,
        Mill.zip_proj, ← Mor.seq_assoc, tMap_seq_tMap]
      rfl
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
