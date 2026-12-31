module

public import OAI.NumberTheory.Langlands.Dominance
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Bundles across a functor, with componentwise quotients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert
open scoped Ac

variable {ι : Type} [Fintype ι]
variable {K N : Ac.{0}} [Tensor K] [Tensor N]
variable {X Y : ι → K} {Z : K}

lemma incl_bundle (f : ∀ i, Mor (X i ⊗ₒ Y i) Z) (i : ι) :
    bipro.incl X i ▷ₐ _ ≫ₐ bundle f = X i ◁ₐ bipro.proj Y i ≫ₐ f i :=
  bipro.incl_descWr ..

lemma incl_bundle_right (f : ∀ i, Mor (X i ⊗ₒ Y i) Z) (i : ι) :
    bipro X ◁ₐ bipro.incl Y i ≫ₐ bundle f = bipro.proj X i ▷ₐ _ ≫ₐ f i := by
  apply bipro.ext_out_wr
  intro j
  rw [raₐ% wr_seq_wl, ← raₐ% wl_seq_wr, incl_bundle, ← raₐ% wl_seq, ← raₐ% wr_seq]
  by_cases h : j = i
  · subst j; simp
  · rw [bipro.incl_proj_ne _ h, bipro.incl_proj_ne _ (Ne.symm h)]
    change (tLeft _).map 0 ≫ₐ _ = (tRight _).map 0 ≫ₐ _
    simp

variable (F : TFun K N)
variable {X' Y' : ι → N} {Z' : N}

/-- Joint quotient arrow. -/
def groupMap (x : ∀ i, Mor (F (X i)) (X' i)) : Mor (F (bipro X)) (bipro X') :=
  (F.biproIso _).hom ≫ₐ bipro.map x

lemma incl_groupMap (x : ∀ i, Mor (F (X i)) (X' i)) (i) :
    F.map (bipro.incl X i) ≫ₐ groupMap F x = x i ≫ₐ bipro.incl X' i := by
  simp [groupMap]

lemma groupMap_proj (x : ∀ i, Mor (F (X i)) (X' i)) (i) :
    groupMap F x ≫ₐ bipro.proj X' i = F.map (bipro.proj X i) ≫ₐ x i := by
  simp [groupMap]

lemma bundle_quotient (f : ∀ i, Mor (X i ⊗ₒ Y i) Z) (f' : ∀ i, Mor (X' i ⊗ₒ Y' i) Z')
    (x : ∀ i, Mor (F (X i)) (X' i)) (y : ∀ i, Mor (F (Y i)) (Y' i)) (z : Mor (F Z) Z')
    (sq : ∀ i, ((F.mul ..).hom ≫ₐ F.map (f i)) ≫ₐ z = x i ⊗ₐ y i ≫ₐ f' i) :
    ((F.mul ..).hom ≫ₐ F.map (bundle f)) ≫ₐ z =
      groupMap F x ⊗ₐ groupMap F y ≫ₐ bundle f' := by
  apply (((F.toAF.seq (tRight (F (bipro Y)))).mapBipro (biproData X))).ext_out
  intro i
  change F.map (bipro.incl X i) ▷ₐ _ ≫ₐ _ = F.map (bipro.incl X i) ▷ₐ _ ≫ₐ _
  have ml := F.mul_nat (bipro.incl X i) (aid (bipro Y))
  have mr := F.mul_nat (aid (X i)) (bipro.proj Y i)
  rw [F.map_aid] at ml mr
  rw [Mor.seq_assoc, raₐ% ml, ← raₐ% F.map_seq, incl_bundle, F.map_seq, Mor.seq_assoc,
    ← raₐ% mr, ← Mor.seq_assoc (F.mul ..).hom, sq]
  rw [raₐ% tMap_seq_tMap, raₐ% tMap_seq_tMap, Mor.aid_seq, Mor.aid_seq, incl_groupMap]
  have split : (x i ≫ₐ bipro.incl X' i) ⊗ₐ groupMap F y =
      x i ⊗ₐ groupMap F y ≫ₐ bipro.incl X' i ▷ₐ _ := by
    rw [tMap_seq_tMap, Mor.seq_aid]
  rw [raₐ% split, incl_bundle, raₐ% tMap_seq_tMap, Mor.seq_aid, groupMap_proj]

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert
