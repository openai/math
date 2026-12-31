module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.Stripe
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.CategoryTheory.Langlands.TensorInterchange
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Stripe products

Tensorator on matched objects and stripe functors; exits respect these.
This yields Validity of tensor and amplified sheets via a spanning-family
check. Exposure note like Sheet: when transporting to dependent sheet
indices one may want explicit `change` or `erw`, as definitional
equalities involving these projections are at default transparency.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Var
open scoped Ac

namespace Sheet

open CategoryTheory.Langlands

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C} {X Y : C}

variable (s : Sheet S X) (t : Sheet S Y)

/-- Right-amplification of a stripe, before sanity conditions.
The target is definitionally a stripe of `s.amp`. -/
def stretch (i : s.ι) (E F : N) :
    IsoA (s.stripe i E ⊗ₒ S.amp F) (s.stripe i (E ⊗ₒ F)) :=
  (tAssoc ..).trans ((IsoA.refl _).tensor (S.amp.mul E F))

variable [TensorExact C]

theorem existsBinding (i : s.ι) (j : t.ι) :
    ∃ e : IsoA ((s.warp i).obj ⊗ₒ (t.warp j).obj)
          ((s.tensor t).warp (i,j)).obj,
      e.hom ≫ₐ ((s.tensor t).warp (i,j)).incl =
        (s.warp i).incl ⊗ₐ (t.warp j).incl :=
  ⟨((s.warp i).incl_monic.tensor (t.warp j).incl_monic).iso
    ((s.tensor t).warp (i,j)).incl_monic
    ((s.tensor t).warp (i,j)).range_incl.symm,
    Mor.Monic.iso_hom ..⟩

def binding (i : s.ι) (j : t.ι) := (s.existsBinding t i j).choose

/-- Join two stripes by the matched identification and amp tensorator. -/
def joinStripe (i : s.ι) (j : t.ι) (E F : N) :
    IsoA (s.stripe i E ⊗ₒ t.stripe j F)
      ((s.tensor t).stripe (i,j) (E ⊗ₒ F)) :=
  (tInterchange ..).trans ((s.binding t i j).tensor (S.amp.mul E F))

theorem binding_incl (i : s.ι) (j : t.ι) :
    (s.binding t i j).hom ≫ₐ ((s.tensor t).warp (i,j)).incl =
      (s.warp i).incl ⊗ₐ (t.warp j).incl :=
  (s.existsBinding t i j).choose_spec

variable {E E' F F' : N}

omit [TensorExact C] in
private theorem stretch_sq {A A' : C} (u : Mor A A')
    (f : Mor E E') (g : Mor F F') :
    (u ⊗ₐ S.amp.map f) ⊗ₐ S.amp.map g ≫ₐ
      ((tAssoc ..).hom ≫ₐ _ ◁ₐ (S.amp.mul ..).hom) =
    ((tAssoc ..).hom ≫ₐ _ ◁ₐ (S.amp.mul ..).hom) ≫ₐ
      u ⊗ₐ S.amp.map (f ⊗ₐ g) := by
  rw [← Mor.seq_assoc, tAssoc_nat]
  simp only [Mor.seq_assoc, tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq, STFun.mul_nat]

omit [TensorExact C] in
theorem stretch_nat (i : s.ι) (f : Mor E E') (g : Mor F F') :
    (s.stripe i).map f ⊗ₐ S.amp.map g ≫ₐ (s.stretch i _ _).hom =
      (s.stretch i _ _).hom ≫ₐ (s.stripe i).map (f ⊗ₐ g) :=
  stretch_sq (S := S) (aid _) f g

omit [TensorExact C] in
private theorem join_sq {A A' B B' Z Z' : C} (u : Mor A A') (v : Mor B B')
    (b : Mor (A ⊗ₒ B) Z) (b' : Mor (A' ⊗ₒ B') Z') (h : Mor Z Z')
    (e : u ⊗ₐ v ≫ₐ b' = b ≫ₐ h) (f : Mor E E') (g : Mor F F') :
    (u ⊗ₐ S.amp.map f) ⊗ₐ (v ⊗ₐ S.amp.map g) ≫ₐ
      ((tInterchange ..).hom ≫ₐ b' ⊗ₐ (S.amp.mul ..).hom) =
    ((tInterchange ..).hom ≫ₐ b ⊗ₐ (S.amp.mul ..).hom) ≫ₐ
      h ⊗ₐ S.amp.map (f ⊗ₐ g) := by
  rw [← Mor.seq_assoc, tInterchange_nat]
  simp only [Mor.seq_assoc, tMap_seq_tMap, STFun.mul_nat, e]

theorem joinStripe_nat (i : s.ι) (j : t.ι) (f : Mor E E') (g : Mor F F') :
    (s.stripe i).map f ⊗ₐ (t.stripe j).map g ≫ₐ (s.joinStripe t i j _ _).hom =
      (s.joinStripe t i j _ _).hom ≫ₐ ((s.tensor t).stripe (i,j)).map (f ⊗ₐ g) :=
  join_sq (S := S) (aid _) (aid _) (s.binding t i j).hom _ (aid _) (by simp) f g

variable {s t}
namespace Valid

private theorem stretch_hem (hs : s.Valid) (i : s.ι) (F : N) :
    hs.exit i ▷ₐ S.amp F ≫ₐ (s.amp F).inc =
      (s.stretch i _ _).hom ≫ₐ (s.amp F).hem i := by
  change _ ≫ₐ s.inc ▷ₐ S.amp F ≫ₐ _ = _
  erw [← Mor.seq_assoc, ← wr_seq, exit_inc]
  have h := stretch_sq (S := S) (s.warp i).incl (s.r.enter i) (aid F)
  rw [AF.map_aid] at h
  exact h

private theorem join_hem (hs : s.Valid) (ht : t.Valid) (i : s.ι) (j : t.ι) :
    hs.exit i ⊗ₐ ht.exit j ≫ₐ (s.tensor t).inc =
      (s.joinStripe t i j _ _).hom ≫ₐ (s.tensor t).hem (i,j) := by
  change _ ≫ₐ s.inc ⊗ₐ t.inc ≫ₐ _ = _
  erw [← Mor.seq_assoc, tMap_seq_tMap, exit_inc, exit_inc]
  exact join_sq (S := S) (s.warp i).incl (t.warp j).incl
    (s.binding t i j).hom (aid _) ((s.tensor t).warp (i,j)).incl
    (by rw [Mor.seq_aid]; exact (binding_incl ..).symm) (s.r.enter i) (t.r.enter j)

theorem across (hs : s.Valid) (V : Sb Y) :
    Finset.univ.sup (fun i => (hs.exit i).range.tensor V) =
      (⊤ : Sb X).tensor V := by
  rw [← hs.sup_range]
  exact (Finset.apply_sup_eq_sup_comp (fun U : Sb X => U.tensor V)
    (fun _ _ => Sb.sup_tensor ..) (Sb.bot_tensor ..)).symm

theorem down (ht : t.Valid) (U : Sb X) :
    Finset.univ.sup (fun i => U.tensor (ht.exit i).range) =
      U.tensor (⊤ : Sb Y) := by
  rw [← ht.sup_range]
  exact (Finset.apply_sup_eq_sup_comp U.tensor
    (Sb.tensor_sup U) (Sb.tensor_bot ..)).symm

theorem amp (hs : s.Valid) (F : N) : (s.amp F).Valid where
  inhabited := hs.inhabited
  split := by
    obtain ⟨p,on,off⟩ := hs.split
    refine ⟨fun i => p i ▷ₐ F, ?_, ?_⟩
    all_goals dsimp only [Sheet.amp, Roster.amp]
    · intro i
      rw [← wr_seq, on, tMap_aid]
    · intro i j hij
      rw [← wr_seq, off hij, zero_tMap]
      rfl
  monic := (hs.monic.tensor (IsoA.refl _).hom_monic).seq
    (((tAssoc ..).trans ((IsoA.refl _).tensor (S.amp.mul ..))).hom_monic)
  range := by
    apply covered (fun i => hs.exit i ▷ₐ S.amp F) _ (fun i => hs.stretch_hem i F)
    change Finset.univ.sup (fun i : s.ι => (hs.exit i ▷ₐ S.amp F).range) = ⊤
    simp only [Mor.range_tensor, Mor.range_aid, hs.across, Sb.top_tensor_top]

theorem tensor (hs : s.Valid) (ht : t.Valid) : (s.tensor t).Valid where
  inhabited := hs.inhabited.map Sum.inl
  split := by
    obtain ⟨p,h,h'⟩ := hs.split
    obtain ⟨q,k,k'⟩ := ht.split
    refine ⟨fun ij => p ij.1 ⊗ₐ q ij.2, ?_, ?_⟩
    all_goals dsimp only [Sheet.tensor, Roster.tensor]
    · intro i
      rw [tMap_seq_tMap, h, k, tMap_aid]
    · intro i j hij
      rw [tMap_seq_tMap]
      by_cases a : i.1 = j.1
      · have b : i.2 ≠ j.2 := fun b => hij (Prod.ext a b)
        rw [k' b, tMap_zero]
        rfl
      · rw [h' a, zero_tMap]
        rfl
  monic := (hs.monic.tensor ht.monic).seq (S.join ..).hom_monic
  range := by
    apply covered (s := s.tensor t) (fun i => hs.exit i.1 ⊗ₐ ht.exit i.2) _
      (fun i => hs.join_hem ht i.1 i.2)
    change Finset.univ.sup (fun i : s.ι × t.ι => (hs.exit i.1 ⊗ₐ ht.exit i.2).range) = ⊤
    apply top_le_iff.mp
    rw [← Sb.top_tensor_top, ← hs.across]
    apply Finset.sup_le
    intro i _
    rw [← ht.down]
    apply Finset.sup_le
    intro j _
    rw [← Mor.range_tensor]
    exact Finset.le_sup (f := fun i : s.ι × t.ι => (hs.exit i.1 ⊗ₐ ht.exit i.2).range)
      (Finset.mem_univ (i,j))

theorem exitTensor (hs : s.Valid) (ht : t.Valid) (i : s.ι) (j : t.ι) :
    hs.exit i ⊗ₐ ht.exit j =
      (s.joinStripe t i j _ _).hom ≫ₐ (hs.tensor ht).exit (i,j) := by
  apply (hs.tensor ht).monic.cancel.mp
  erw [Mor.seq_assoc, exit_inc]
  exact join_hem ..

theorem exitAmp (hs : s.Valid) (F : N) (i : s.ι) :
    hs.exit i ▷ₐ S.amp F =
      (s.stretch i _ _).hom ≫ₐ (hs.amp F).exit i := by
  apply (hs.amp F).monic.cancel.mp
  erw [Mor.seq_assoc, exit_inc]
  exact stretch_hem ..

theorem sectorTensor (hs : s.Valid) (ht : t.Valid) (i : s.ι) (j : t.ι) :
    (s.tensor t).sector (i,j) = (s.sector i).tensor (t.sector j) := by
  erw [← (hs.tensor ht).range_exit, ← hs.range_exit, ← ht.range_exit,
    ← Mor.range_tensor, exitTensor, Mor.range_seq, Mor.Epic.range (IsoA.hom_epic _),
    Mor.push_top]
  rfl

theorem sectorAmp (hs : s.Valid) (F : N) (i : s.ι) :
    (s.amp F).sector i = (s.sector i).tensor ⊤ := by
  erw [← (hs.amp F).range_exit, ← hs.range_exit, ← Mor.range_aid, ← Mor.range_tensor,
    exitAmp, Mor.range_seq, Mor.Epic.range (IsoA.hom_epic _), Mor.push_top]
  rfl
