module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.ShelfSingle
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous

import OAI.NumberTheory.Langlands.LatticeModifications.ShelfZip
import OAI.NumberTheory.Langlands.LatticeModifications.Station.Bare
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.LatticeModifications.Quota

/-! # Assembling ordinary saturation from single slots -/

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

public lemma Badges.slot_induction (P : Badges → Prop) (emp : P ∅)
    (one : ∀ {A k}, A.slots = {k} → P A)
    (zip : ∀ {A B W : Badges}, CatWords A B W → Disjoint A.slots B.slots → P A → P B → P W)
    (W : Badges) : P W := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with h|⟨b,hb⟩
    · simpa [h]
    let A := Badges.atSlot W b.slot
    have sub : A ⊆ W := fun _ h => (Badges.mem_atSlot.mp h).1
    have ha : b ∈ A := Badges.mem_atSlot.mpr ⟨hb,rfl⟩
    have cw : CatWords A (W \ A) W :=
      CatWords.symm ⟨Finset.sdiff_disjoint,Finset.sdiff_union_of_subset sub⟩
    have e : A.slots = {b.slot} := by
      apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr
        (Finset.mem_image_of_mem _ ha))
      intro i hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_singleton.mpr (Badges.mem_atSlot.mp hx).2
    refine zip cw ?_ (one e) (ih _ ⟨cw.right,fun t => (Finset.mem_sdiff.mp (t hb)).2 ha⟩)
    rw [e]
    apply Finset.disjoint_left.mpr
    intro i h hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp hx
    exact n (Badges.mem_atSlot.mpr ⟨m,Finset.mem_singleton.mp h⟩)

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {ok : l.Quake → Prop}

lemma live_left {I : Type} {U : UFrame I} {r : Station I l y}
    {P : Reserve} {A B W : Badges} (h : CatWords A B W) (d : Disjoint A.slots B.slots)
    (w : r.Live U P W) : r.Live U P A := by
  intro i hi
  rw [← h.slotLeft d hi]
  exact w i (Finset.image_subset_image h.left hi)

variable [BT.AptAPI.{0}] [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

public theorem Fleet.Rigorous.shelfLaw (hf : f.Rigorous) (hs : f.ShelfSingle l ok) :
    f.ShelfLaw l ok := by
  intro I U _ y r C _ _ _ _ _ _ _ _ _ D v P W hd
  choose q hq eq using fun i => hf.member (hd i)
  obtain rfl : (fun i => (q i).vox) = D := funext eq
  let : ∀ i, Subsingleton (Eval (C i)) := fun i => (hq i).scalar
  have rank i := hf.rankLaw (hd i)
  induction W using Badges.slot_induction with
  | emp =>
    intro _ _ _ _ hv
    exact r.shelf_bare _ _ _ rank hv v
  | one e => exact hs _ _ hd ⟨_,e⟩
  | zip h d ia ib =>
    intro valid fit live width hv
    have a := valid.region h.left (fun _ hi => (h.slotLeft d hi).symm)
    have b := valid.region h.right (fun _ hi => (h.symm.slotLeft d.symm hi).symm)
    exact Station.shelf_zip h r q _ _ d v
      (ia a (fun _ hz => fit _ (Finset.image_subset_image h.left hz))
        (live_left h d live) width (a.capsule_valid rank _ _))
      (ib b (fun _ hz => fit _ (Finset.image_subset_image h.right hz))
        (live_left h.symm d.symm live) width (b.capsule_valid rank _ _))

end OAI.NumberTheory.Langlands.LatticeModifications
