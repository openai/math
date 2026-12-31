module

public import OAI.NumberTheory.Langlands.Recording.Room.Boost.BoostSlot
public import OAI.NumberTheory.Langlands.Recording.MatchCost
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! # Invariance under boosting -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording

open CategoryTheory.Langlands

open scoped Ac
open Equiv

variable {C : Ac.{0}} [Tensor C] {S : Type} [Finite S] (X : S → C)
    {U V W : C}

/-- If W splits off V, do so in a cylinder too. -/
def amp (Y : C) (e : IsoA W (U ⊗ₒ V)) : IsoA (Y ⊗ₒ W) ((Y ⊗ₒ U) ⊗ₒ V) :=
  ((IsoA.refl _).tensor e).trans (tAssoc ..).symm

lemma amp_left {Y Z : C} (e : IsoA W (U ⊗ₒ V))
    (f : Mor Y Z) (k : Mor W W) (l : Mor U U)
    (h : k ≫ₐ e.hom = e.hom ≫ₐ l ▷ₐ V) :
    f ⊗ₐ k ≫ₐ (amp _ e).hom = (amp _ e).hom ≫ₐ (f ⊗ₐ l) ▷ₐ V := by
  simp only [amp, IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom, IsoA.symm_hom, Mor.seq_assoc]
  rw [← tAssoc_inv_nat, ← Mor.seq_assoc, ← Mor.seq_assoc (_ ◁ₐ e.hom),
    ← tMap_seq, ← tMap_seq, Mor.seq_aid, Mor.aid_seq, h]

lemma amp_bySector (e : IsoA W (U ⊗ₒ V))
    (f : S → Mor W W) (g : S → Mor U U)
    (h : ∀ s, f s ≫ₐ e.hom = e.hom ≫ₐ g s ▷ₐ V) :
    bySector X f ≫ₐ (amp _ e).hom =
      (amp _ e).hom ≫ₐ bySector X g ▷ₐ V := by
  refine sector_ext_out X fun s => ?_
  rw [← Mor.seq_assoc, incl_bySector, amp_left _ _ _ _ (h s),
    ← Mor.seq_assoc _ (amp _ e).hom, amp_left _ _ _ (aid _) (by simp),
    Mor.seq_assoc, ← tMap_seq, incl_bySector, Mor.aid_seq]

variable {I : Type} [Finite I] {A : Room I C}

lemma slotMap_pair (π : Perm I) (f : ∀ i, Mor (A.pair i (π i)) (A.pair i (π i))) :
    slotMap π f ≫ₐ (A.pairUp π).hom = (A.pairUp π).hom ≫ₐ tAllMap f := by simp [slotMap]

namespace Room.Boost

lemma slotSplit_square (b : A.Boost) (π : Perm I) (f : A.End) :
    slotMap π (fun i => b.map f i (π i)) ≫ₐ b.slotSplit.hom =
      b.slotSplit.hom ≫ₐ slotMap π (fun i => f i (π i)) ▷ₐ _ := by
  rw [← ((A.pairUp π).tensor (b.extra.pairUp π)).hom_isIso.cancel_right,
    Mor.seq_assoc, Mor.seq_assoc, IsoA.tensor_hom, ← slotSplit_pair,
    ← Mor.seq_assoc, slotMap_pair, Mor.seq_assoc,
    batch_square (fun i => b.pairIso i (π i)) _ _ (fun i => f i (π i)) (fun _ => aid _)
      (fun _ => by simp [map]),
    tAllMap_aid, ← Mor.seq_assoc, slotSplit_pair,
    Mor.seq_assoc, ← tMap_seq, ← tMap_seq, slotMap_pair, Mor.seq_aid, Mor.aid_seq]

omit [Finite I] in
lemma auto_mapSlot (b : A.Boost) {f : A.End} (hf : A.Auto f) : b.target.Auto (b.map f) :=
  fun i j => (b.pairIso i j).hom_isIso.seq
    ((((hf i j).iso.tensor (.refl _)).hom_isIso).seq (b.pairIso i j).inv_isIso)

end Room.Boost

variable [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C]

lemma amp_cylinder {Y : C} (e : IsoA W (U ⊗ₒ V)) (F : Score (Sb Y)) :
    (amp Y e).score (F.cylinder W) = (F.cylinder U).cylinder V := by
  rw [amp, IsoA.trans_score, IsoA.refl_tensor_score, ← Score.assoc_cylinder, IsoA.symm_score_score]

namespace matchMotion
variable {X} (p : S → Perm I) (F : Score (Sb (bipro X)))

lemma cost_boost (b : A.Boost) {f : A.End} (hf : A.Auto f) (hb : b.extra.Pos) :
    (matchMotion p F).cost b.target (b.map f) = (matchMotion p F).cost A f := by
  rw [cost_eq _ _ (b.auto_mapSlot hf), cost_eq _ _ hf,
    IsoA.cost_square _ _ _ ((iso X p hf).tensor (.refl b.extra.slot))
      (amp _ b.slotSplit) (amp _ b.slotSplit),
    amp_cylinder, IsoA.tensor_cost _ _ _ _ (pos_slot hb)]
  rw [IsoA.tensor_hom, IsoA.refl_hom, iso_hom, iso_hom, matched, matched]
  exact amp_bySector _ _ _ _ (fun _ => b.slotSplit_square _ _)

end matchMotion
end OAI.NumberTheory.Langlands.Recording
