module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Pockets

An active coin can be spent next to a spectator X.
These operations lift into arbitrary contexts.
Thinking of a coined insertion as a composite:
pocket carrier; insert; empty residual pocket.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open CategoryTheory.Langlands

open Supply
open scoped Ac

variable {B : Bench} {X X' Y Z D E : B.N}

abbrev ReturnCoin (B : Bench) (Y : B.N) := B.Arr Y (tUnit B.N)

def pocket (X : B.N) (f : Coin B Y) : B.Arr X (X ⊗ₒ Y) :=
  B.F.map (tRUnit _).inv ≫ₐ B.A.wl X f

def redeem (X : B.N) (f : ReturnCoin B Y) : B.Arr (X ⊗ₒ Y) X :=
  B.A.wl X f ≫ₐ B.F.map (tRUnit _).hom

def spend (m : Mor (X ⊗ₒ Y) Z) (f : Coin B Y) : B.Arr X Z :=
  B.F.map (tRUnit _).inv ≫ₐ B.A.wl X f ≫ₐ B.F.map m

theorem spend_eq (m : Mor (X ⊗ₒ Y) Z) (f : Coin B Y) :
    spend m f = pocket X f ≫ₐ B.F.map m :=
  (Mor.seq_assoc ..).symm

theorem pocket_seq (X : B.N) (f : Coin B Y) (g : B.Arr Y Z) :
    pocket X (f ≫ₐ g) = pocket X f ≫ₐ B.A.wl X g := by
  rw [pocket,pocket,Active.wl_seq,Mor.seq_assoc]

theorem pocket_natural (a : Mor X X') (f : Coin B Y) :
    pocket X f ≫ₐ B.F.map (a ▷ₐ Y) = B.F.map a ≫ₐ pocket X' f := by
  rw [pocket,pocket,Mor.seq_assoc,Active.wl_natural,
    ← Mor.seq_assoc,← B.F.map_seq,← tRUnit_inv_nat,B.F.map_seq,Mor.seq_assoc]

theorem redeem_natural (a : Mor X X') (f : ReturnCoin B Y) :
    redeem X f ≫ₐ B.F.map a = B.F.map (a ▷ₐ Y) ≫ₐ redeem X' f := by
  rw [redeem,redeem,Mor.seq_assoc,← B.F.map_seq,← tRUnit_nat,
    B.F.map_seq,raₐ% Active.wl_natural]

theorem wl_iso (X : B.N) {f : B.Arr Y Z} (h : f.IsIso) : (B.A.wl X f).IsIso := by
  obtain ⟨g,k,l⟩ := h
  exact ⟨B.A.wl X g, by rw [← B.A.wl_seq, k, B.A.wl_aid],
    by rw [← B.A.wl_seq,l,B.A.wl_aid]⟩

theorem pocket_iso (X : B.N) {f : Coin B Y} (h : f.IsIso) : (pocket X f).IsIso :=
  (B.F.map_isIso (IsoA.inv_isIso _)).seq (wl_iso _ h)

theorem redeem_iso (X : B.N) {f : ReturnCoin B Y} (h : f.IsIso) : (redeem X f).IsIso :=
  (wl_iso _ h).seq (B.F.map_isIso (IsoA.hom_isIso _))

theorem redeem_assoc (X Z : B.N) (f : ReturnCoin B Y) :
    redeem (X ⊗ₒ Z) f =
      B.F.map (tAssoc X Z _).hom ≫ₐ B.A.wl X (redeem Z f) := by
  rw [redeem,redeem,B.A.wl_seq,B.A.wl_passive, ← raₐ% B.A.wl_assoc, ← B.F.map_seq,tAssoc_tRUnit]

private theorem tri (X Z : B.N) :
    (tRUnit (X ⊗ₒ Z)).inv ≫ₐ (tAssoc X Z _).hom = X ◁ₐ (tRUnit Z).inv := by
  have e : (tAssoc X Z _).hom = (tRUnit (X ⊗ₒ Z)).hom ≫ₐ X ◁ₐ (tRUnit Z).inv := by
    rw [← tAssoc_tRUnit,Mor.seq_assoc,← wl_seq,IsoA.hom_inv,tMap_aid,Mor.seq_aid]
  rw [e,IsoA.inv_hom_seq]

theorem pocket_assoc (X Z : B.N) (f : Coin B Y) :
    pocket (X ⊗ₒ Z) f ≫ₐ B.F.map (tAssoc X Z _).hom =
      B.A.wl X (pocket Z f) := by
  rw [pocket,pocket,B.A.wl_seq,B.A.wl_passive,Mor.seq_assoc,
    B.A.wl_assoc,← Mor.seq_assoc,← B.F.map_seq,tri]

theorem redeem_assoc_inv (X Z : B.N) (f : ReturnCoin B Y) :
    B.A.wl X (redeem Z f) =
      B.F.map (tAssoc X Z _).inv ≫ₐ redeem (X ⊗ₒ Z) f := by
  rw [redeem_assoc,← Mor.seq_assoc,← B.F.map_seq,IsoA.inv_hom,B.F.map_aid,Mor.aid_seq]

theorem spend_cash (m : Mor (X ⊗ₒ Y) Z) (f : Mor D (Y ⊗ₒ E))
    (i : Coin B D) (o : ReturnCoin B E) :
    spend m (cash f i o) =
      pocket X i ≫ₐ B.F.map (Insert.one m f) ≫ₐ redeem Z o := by
  rw [spend_eq]
  change pocket _ (i ≫ₐ B.F.map f ≫ₐ redeem Y o) ≫ₐ _ = _
  rw [pocket_seq,B.A.wl_seq,B.A.wl_passive,redeem_assoc_inv]
  simp only [Insert.one,B.F.map_seq,Mor.seq_assoc]
  rw [redeem_natural]

theorem spend_merge {W W' : B.N}
    (f : Coin B Y)
    (a : Mor (Z ⊗ₒ X) W) (b : Mor (Z ⊗ₒ X') W')
    (m : Mor (X ⊗ₒ Y) X') (n : Mor (W ⊗ₒ Y) W')
    (h : a ▷ₐ Y ≫ₐ n = (tAssoc _ _ _).hom ≫ₐ Z ◁ₐ m ≫ₐ b) :
    B.F.map a ≫ₐ spend n f = B.A.wl Z (spend m f) ≫ₐ B.F.map b := by
  rw [spend_eq,spend_eq,B.A.wl_seq,B.A.wl_passive,
    ← raₐ% pocket_natural,← B.F.map_seq,h,B.F.map_seq,
    raₐ% pocket_assoc,B.F.map_seq,Mor.seq_assoc]

variable {I : Type} {M : Machine I} {i : I}

theorem Machine.mul_grade (M : Machine I) (i) {A B C}
    (h : deg A + deg B = deg C) :
    (M.book i).mul A B C = (M.R i).mul h :=
  dite_eq_left h

theorem put_cash {A B C} {D E : M.N i}
    (f : Mor D (M.V i B ⊗ₒ E)) (g : Coin (M.bench i) D) (o : ReturnCoin (M.bench i) E) :
    put M i A B C (cash f g o) =
      pocket _ g ≫ₐ (M.bench i).F.map (Insert.one ((M.book i).mul A B C) f) ≫ₐ redeem _ o :=
  spend_cash ..

theorem put_merge {A B C AB BC W}
    (e : CatWords A B AB) (d : CatWords AB C W)
    (e' : CatWords B C BC) (d' : CatWords A BC W)
    (f : EntryCoin M i C) :
    let v := M.book i
    let b := M.bench i
    b.F.map (v.mul A B AB) ≫ₐ put M i AB C W f =
      b.A.wl (M.V i A) (put M i B C BC f) ≫ₐ b.F.map (v.mul A BC W) := by
  apply spend_merge
  rw [M.mul_grade _ e.add,M.mul_grade _ d.add,M.mul_grade _ e'.add,M.mul_grade _ d'.add]
  exact (M.R i).assoc ..

private theorem runit_aux (M : Machine I) (i) (g h) (e : 0 = h) (d : g+h = g) :
    let R := M.R i
    (castArrow rfl (congrArg R.v e) R.unit.hom).IsIso ∧
    (R.mul d).IsIso ∧
    R.v g ◁ₐ castArrow rfl (congrArg R.v e) R.unit.hom ≫ₐ R.mul d = (tRUnit _).hom := by
  subst h
  refine ⟨(IsoA.hom_isIso _),?_,(M.R i).runit _⟩
  have s := (tRUnit ((M.R i).v g)).hom_isIso
  rw [← (M.R i).runit] at s
  exact s.of_seq_right ((IsoA.refl _).tensor (M.R i).unit).hom_isIso

theorem Machine.runit (M : Machine I) (i) (A) :
    let b := M.book i
    b.unit.IsIso ∧ (b.mul A ∅ A).IsIso ∧
    b.v A ◁ₐ b.unit ≫ₐ b.mul A ∅ A = (tRUnit _).hom := by
  dsimp only
  rw [M.mul_grade _ (by rw [deg_empty,add_zero])]
  exact runit_aux M i _ _ deg_empty.symm _

theorem put_empty_iso {A} {g : EntryCoin M i ∅} (h : g.IsIso) : (put M i A ∅ A g).IsIso :=
  ((M.bench i).F.map_isIso (IsoA.inv_isIso _)).seq
    ((wl_iso _ h).seq ((M.bench i).F.map_isIso (M.runit _ _).2.1))

def Machine.penny (M : Machine I) (i) : EntryCoin M i ∅ :=
  (M.bench i).F.map (M.book i).unit

theorem Machine.penny_iso (M : Machine I) (i) : (M.penny i).IsIso :=
  (M.bench i).F.map_isIso (M.runit _ ∅).1

theorem Machine.penny_mint (M : Machine I) (i) : Mint M i ∅ (M.penny i) :=
  .inr ⟨rfl,M.penny_iso i⟩

theorem put_penny (M : Machine I) (i) (A) : put M i A ∅ A (M.penny i) = aid _ := by
  rw [put,Machine.penny, Active.wl_passive,
    ← AF.map_seq,(M.runit _ _).2.2,← AF.map_seq,IsoA.inv_hom,AF.map_aid]

def Slip.penny (M : Machine I) (i) (A : Tokens) : Slip M i := ⟨A,∅,M.penny i⟩

theorem Slip.penny_valid {A : Tokens} (p : A.Plain) :
    (penny M i A).Valid A :=
  ⟨⟨fun _ h => h,p,rfl,fun _ h _ _ _ => h⟩, (Finset.sdiff_self ..).symm,M.penny_mint i⟩

theorem Slip.penny_map (A) : (penny M i A).map A = aid _ :=
  put_penny ..

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
