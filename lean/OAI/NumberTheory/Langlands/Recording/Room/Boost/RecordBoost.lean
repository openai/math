module

public import OAI.NumberTheory.Langlands.Recording.Record.Transfer.RecordTransfer
public import OAI.NumberTheory.Langlands.Recording.MatchBoost
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! # Boosting preserves drift -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.Room.Boost

open CategoryTheory.Langlands

open scoped Ac
open Equiv Record

variable {C : Ac.{0}} [Tensor C] {I : Type} [Finite I] {A : Room I C}

lemma carries_amp {X Y W W' U U' V : C}
    (f : Mor X Y) {k : Mor W W'} {l : Mor U U'}
    (e : IsoA W (U ⊗ₒ V)) (e' : IsoA W' (U' ⊗ₒ V))
    (h : k ≫ₐ e'.hom = e.hom ≫ₐ l ▷ₐ V) :
    (tRight V).Carries (amp _ e).symm (amp _ e').symm (f ⊗ₐ l) (f ⊗ₐ k) := by
  change (f ⊗ₐ l) ▷ₐ V ≫ₐ (amp _ e').inv = (amp _ e).inv ≫ₐ f ⊗ₐ k
  rw [← (amp _ e').hom_isIso.cancel_right, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid,
    Mor.seq_assoc, ← (amp _ e).hom_isIso.cancel_left, IsoA.hom_inv_seq]
  simp only [amp, IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom, IsoA.symm_hom, Mor.seq_assoc]
  rw [← tAssoc_inv_nat, ← Mor.seq_assoc, ← Mor.seq_assoc (f ⊗ₐ k),
    ← tMap_seq, ← tMap_seq, Mor.seq_aid, Mor.aid_seq, h]

variable (b : A.Boost)

def split (π : Perm I) (U : I → C) :
    IsoA (tAll (fun i => U i ⊗ₒ b.extra.pair i (π i))) (tAll U ⊗ₒ b.extra.slot) :=
  (batch (fun _ => .refl _)).trans ((IsoA.refl _).tensor (b.extra.pairUp π).symm)

lemma split_hom (π : Perm I) (U : I → C) :
    (b.split π U).hom =
      (batch (fun _ => .refl _)).hom ≫ₐ tAll U ◁ₐ (b.extra.pairUp π).inv := rfl

lemma split_nat (π : Perm I) {U V : I → C} (f : ∀ i, Mor (U i) (V i)) :
    tAllMap (fun i => f i ▷ₐ b.extra.pair i (π i)) ≫ₐ (b.split π V).hom =
      (b.split π U).hom ≫ₐ tAllMap f ▷ₐ _ := by
  rw [split_hom, split_hom, ← Mor.seq_assoc,
    batch_square (fun _ => .refl _) _ _ f (fun _ => aid _) (by simp),
    tAllMap_aid, Mor.seq_assoc, Mor.seq_assoc, wr_seq_wl, wl_seq_wr]

lemma split_inc (π : Perm I) {U : I → C} (f : ∀ i, Mor (U i) (A.pair i (π i))) :
    (tAllMap (fun i => f i ▷ₐ _ ≫ₐ (b.pairIso i (π i)).inv) ≫ₐ (b.target.pairUp π).inv) ≫ₐ
        b.slotSplit.hom =
      (b.split π U).hom ≫ₐ (tAllMap f ≫ₐ (A.pairUp π).inv) ▷ₐ _ := by
  rw [← ((A.pairUp π).tensor (b.extra.pairUp π)).hom_isIso.cancel_right, IsoA.tensor_hom,
    Mor.seq_assoc, ← slotSplit_pair, Mor.seq_assoc, IsoA.inv_hom_seq,
    batch_square (fun _ => .refl _) _ _ f (fun _ => aid _) (by simp),
    tAllMap_aid, Mor.seq_assoc, tMap_seq_tMap, Mor.aid_seq, Mor.seq_assoc,
    IsoA.inv_hom, Mor.seq_aid, split_hom, Mor.seq_assoc, tMap_seq_tMap,
    Mor.aid_seq, IsoA.inv_hom]

attribute [local instance_reducible] source Record.target

variable {S L : Type} [Finite S]

def transfer (X : S → C) (p : S → Perm I) (P : A.PairLayers L) :
    Transfer (tRight b.extra.slot) X X p P (b.pairs P) where
  total := (amp _ b.slotSplit).symm
  pre a := (amp _ (b.split (p a.1) _)).symm
  post a := (amp _ (b.split (p a.1) _)).symm
  inc _ := carries_amp _ _ _ (b.split_inc _ _)
  read _ := carries_amp _ _ _ (b.split_nat _ _)

variable [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C]
  {R : Type} [Finite L] [LinearOrder L] [Fintype R] [LinearOrder R]
  {r : Label S I L R} {X : S → C} {P : A.PairLayers L}

lemma drift_iff (hb : b.extra.Pos) (hp : ∀ i j, (P i j).Valid) (hr : Ordered r)
    (p : S → Perm I) (F : Score (Sb (bipro X))) (δ) :
    Drift p (b.pairs P) hr F δ ↔ Drift p P hr F δ := by
  refine (b.transfer X p P).drift_iff (tRight_scales _) hp hr ?_
    (matchMotion.pos_slot hb) rfl δ
  change (amp _ b.slotSplit).symm.score ((F.cylinder A.slot).cylinder _) = _
  rw [← amp_cylinder b.slotSplit, IsoA.symm_score_score]
  rfl

end OAI.NumberTheory.Langlands.Recording.Room.Boost
