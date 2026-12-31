module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StillJoin
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Fresh coins and commuting diamonds -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bursary

open CategoryTheory.Langlands

open Supply PIT Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M}

private theorem no_flip (B : Bench) :
    (tBraid (tUnit B.N) (tUnit B.N)).hom = aid _ := by
  have e := tBraid_tRUnit (tUnit B.N)
  rw [tLUnit_tUnit] at e
  exact (IsoA.hom_isIso _).cancel_right.mp (e.trans (Mor.aid_seq _).symm)

private theorem expose {B : Bench} {X Y Z : B.N} (f : Coin B X) (g : Coin B Y)
    (m : Mor (X ⊗ₒ Y) Z) :
    B.F.map (tRUnit _).hom ≫ₐ f ≫ₐ spend m g = B.A.map f g ≫ₐ B.F.map m := by
  rw [← raₐ% B.A.wr_unit]
  simp only [spend, ← raₐ% AF.map_seq,IsoA.hom_inv, AF.map_aid,
    Mor.aid_seq,Active.map,Mor.seq_assoc]

private theorem switch {B : Bench} {X Y Z : B.N} {f : Coin B X} {g : Coin B Y}
    (j : B.A.Commute f g) {m : Mor (X ⊗ₒ Y) Z} {n : Mor (Y ⊗ₒ X) Z}
    (e : m = (tBraid X Y).hom ≫ₐ n) :
    f ≫ₐ spend m g = g ≫ₐ spend n f := by
  apply (B.F.map_isIso (IsoA.hom_isIso (tRUnit _))).cancel_left.mp
  rw [expose, expose,e,B.F.map_seq,← Mor.seq_assoc,j.braid,no_flip,B.F.map_aid,Mor.aid_seq]

theorem square {i : I} {A B C E D Y} (ab : CatWords A D B)
    (ac : CatWords A Y C) (be : CatWords B Y E) (ce : CatWords C D E)
    {f : EntryCoin M i D} {g : EntryCoin M i Y} (j : (M.bench i).A.Commute f g) :
    put M i A D B f ≫ₐ put M i B Y E g = put M i A Y C g ≫ₐ put M i C D E f := by
  let W := D ∪ Y
  have dy : CatWords D Y W := ⟨be.disj.mono_left ab.right,rfl⟩
  have yd : CatWords Y D W := ⟨dy.disj.symm,Finset.union_comm ..⟩
  have ae : CatWords A W E :=
    deg_cat (by rw [← dy.add,← add_assoc,ab.add,be.add])
  rw [← put_extra ab be dy ae,← put_extra ac ce yd ae]
  congr 1
  apply switch j
  rw [M.mul_grade _ dy.add,M.mul_grade _ yd.add]
  exact (M.R i).braid ..

def Across {D Y : I → Tokens} (f : Coins M D) (g : Coins M Y) :=
  ∀ i, (M.bench i).A.Commute (f i) (g i)

theorem freshCoin (w : Wealth M) {D D' : I → Tokens} (f : Coins M D) (g : Coins M D')
    (Y : I → Tokens) :
    ∃ h : Coins M Y, Across f h ∧ Across g h ∧ ∀ i, Mint M i (Y i) (h i) := by
  have k (i) : ∃ h, Mint M i (Y i) h ∧
      (M.bench i).A.Commute (f i) h ∧ (M.bench i).A.Commute (g i) h := by
    obtain ⟨r,a,b⟩ := (M.bench i).s.exists_tiny (f i)
    obtain ⟨t,c,d⟩ := (M.bench i).s.exists_tiny (g i)
    obtain ⟨h,m,n⟩ := mint_bank (w i) ((M.bench i).S.bank_top.sdiff (a.sup c)) (Y i)
    have u : Disjoint (r ⊔ t) (⊤ \ (r ⊔ t)) := disjoint_sdiff_self_right
    exact ⟨h,m,b.commute n (u.mono_left le_sup_left),d.commute n (u.mono_left le_sup_right)⟩
  choose h m f g using k
  exact ⟨h,f,g,m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Bursary
