module

public import OAI.NumberTheory.Langlands.Recording.Matched
import OAI.CategoryTheory.Langlands.AllBasic
public import OAI.CategoryTheory.Langlands.AllPerm
import OAI.CategoryTheory.Langlands.AllMul
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.CategoryTheory.Langlands.TensorInterchange
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Single-position action only depends on the match at that position. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.Room

open CategoryTheory.Langlands

open scoped Ac
open Equiv

variable {C : Ac.{0}} [Tensor C] {I : Type} [Finite I]
    (A : Room I C)

attribute [local instance_reducible] Room.slot

abbrev peelRest (i j : I) :=
  (tAll fun k : {k // k ≠ i} => A.left k) ⊗ₒ (tAll fun k : {k // k ≠ j} => A.right k)

/-- Single pair first. -/
def peel (i j : I) : IsoA A.slot (A.pair i j ⊗ₒ A.peelRest i j) :=
  ((tAllPeel _ i).tensor (tAllPeel _ j)).trans (tInterchange ..)

variable (π : Perm I)

def restUp (i : I) :
    IsoA (A.peelRest i (π i)) (tAll fun k : {k // k ≠ i} => A.pair k (π k)) :=
  ((IsoA.refl _).tensor (tAllRestPerm A.right π i)).trans (tAllMul ..)

lemma peel_pair (i : I) :
    (A.pairUp π).hom ≫ₐ (tAllPeel _ i).hom =
      (A.peel i (π i)).hom ≫ₐ _ ◁ₐ (A.restUp π i).hom := by
  have h := congrArg IsoA.hom (tAllPerm_peel A.right π i)
  simp only [pairUp, peel, restUp, IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom,
    Mor.seq_assoc] at h ⊢
  rw [tAllMul_peel, ← Mor.seq_assoc, ← tMap_seq, h, Mor.aid_seq]
  conv =>
    lhs
    rw [← Mor.seq_aid (tAllPeel A.left i).hom, tMap_seq, Mor.seq_assoc,
      ← Mor.seq_assoc (aid _ ⊗ₐ (aid _ ⊗ₐ (tAllRestPerm A.right π i).hom)),
      ← tMap_aid (A.left i), tInterchange_nat]
  rw [Mor.seq_assoc, ← tMap_seq, tMap_aid, Mor.aid_seq]

def scan (f : A.End) (i j : I) : Mor A.slot A.slot :=
  (A.peel i j).hom ≫ₐ f i j ▷ₐ _ ≫ₐ (A.peel i j).inv

lemma slotMap_scan (f : A.End) (i : I) (h : ∀ k, k ≠ i → f k (π k) = aid _) :
    slotMap π (fun k => f k (π k)) = A.scan f i (π i) := by
  let v := ((IsoA.refl (A.pair i (π i))).tensor (A.restUp π i))
  rw [scan, ← (A.peel i (π i)).hom_isIso.cancel_right]
  simp only [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  rw [← v.hom_isIso.cancel_right, Mor.seq_assoc]
  simp only [v, IsoA.tensor_hom, IsoA.refl_hom]
  rw [← A.peel_pair, slotMap]
  simp only [Mor.seq_assoc, IsoA.inv_hom_seq]
  rw [tAllPeel_nat]
  simp_rw [fun k : {k // k ≠ i} => h k k.2, tAllMap_aid]
  rw [← Mor.seq_assoc, A.peel_pair, Mor.seq_assoc, wl_seq_wr, wr_seq_wl]

lemma scan_small [Abel C] [Measured C] [TensorMeasured C]
    (f : A.End) (i j : I) {ε : ℝ}
    (h : (len C).rk (f i j - aid _) ≤ ε * len C (A.pair i j)) :
    (len C).rk (A.scan f i j - aid _) ≤ ε * len C A.slot := by
  have he : A.scan f i j - aid _ =
      (A.peel i j).hom ≫ₐ (f i j - aid _) ▷ₐ _ ≫ₐ (A.peel i j).inv := by
    rw [scan, sub_tMap, Mor.sub_seq, Mor.seq_sub, tMap_aid, Mor.aid_seq, IsoA.hom_inv]
  rw [he, (len C).rk_epic_seq (A.peel i j).hom_epic,
    (len C).rk_seq_monic _ (A.peel i j).inv_monic,
    rk_tensor_map, Length.rk_aid, (len C).iso (A.peel i j),
    len_tObj (A.pair i j), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h ((len C).nonneg _)

end OAI.NumberTheory.Langlands.Recording.Room
