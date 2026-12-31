module

public import OAI.NumberTheory.Langlands.Recording.Desk

/-! Desk layers componentwise. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Desk

open CategoryTheory.Langlands

open scoped Ac
open Equiv

variable {C : Ac} [Tensor C] {S I L : Type} (R : Desk C I L)

abbrev leaf (l : I → L) (i : I) := (R.sheet i).source (l i)

variable [Finite S] [Finite I] (X : S → C) (p : S → Perm I)

abbrev sources (l : I → L) (s : S) := X s ⊗ₒ tAll (R.leaf l)

lemma incl_inc (l : Answer I L) (s : S) :
    bipro.incl (R.sources X (ofLex l)) s ≫ₐ (R.layers X p).inc l =
      bipro.incl X s ⊗ₐ (R.sheets.inc l ≫ₐ (R.matchIso (p s)).inv) := by
  change _ ≫ₐ bipro.map (fun s => (R.sectors (X s) (p s)).inc l) ≫ₐ
    ((tRight R.slot).biproIso X).inv = _
  erw [bipro.incl_map_seq, AF.incl_biproIso_inv (tRight R.slot) X]
  change (_ ◁ₐ R.sheets.inc l ≫ₐ _ ◁ₐ (R.matchIso (p s)).inv) ≫ₐ
    bipro.incl X s ▷ₐ _ = _
  rw [← tMap_seq, ← tMap_seq, Mor.aid_seq, Mor.aid_seq, Mor.seq_aid]

lemma incl_read (l : Answer I L) (s : S) :
    bipro.incl (R.sources X (ofLex l)) s ≫ₐ (R.layers X p).read l =
      X s ◁ₐ R.sheets.read l ≫ₐ bipro.incl (R.pieces X (ofLex l)) s :=
  bipro.incl_map ..

lemma inc_proj (l : Answer I L) (s : S) :
    (R.layers X p).inc l ≫ₐ bipro.proj X s ▷ₐ _ =
      bipro.proj (R.sources X (ofLex l)) s ≫ₐ
        X s ◁ₐ (R.sheets.inc l ≫ₐ (R.matchIso (p s)).inv) := by
  change (bipro.map (fun s => (R.sectors (X s) (p s)).inc l) ≫ₐ
    ((tRight R.slot).biproIso X).inv) ≫ₐ (tRight R.slot).map (bipro.proj X s) = _
  erw [Mor.seq_assoc, AF.biproIso_inv_proj, bipro.map_proj]
  congr 1
  exact (tMap_seq ..).symm.trans (by rw [Mor.aid_seq]; rfl)

lemma read_proj (l : Answer I L) (s : S) :
    (R.layers X p).read l ≫ₐ bipro.proj (R.pieces X (ofLex l)) s =
      bipro.proj (R.sources X (ofLex l)) s ≫ₐ X s ◁ₐ R.sheets.read l :=
  bipro.map_proj ..

end OAI.NumberTheory.Langlands.Recording.Desk
