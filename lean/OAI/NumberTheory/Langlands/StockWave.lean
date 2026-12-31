module

public import OAI.NumberTheory.Langlands.DG.Mist
public import OAI.NumberTheory.Langlands.IntegerDb
public import OAI.NumberTheory.Langlands.StockVault
public import OAI.NumberTheory.Langlands.StorageCountable
import OAI.NumberTheory.Langlands.DG.GermFamily.Silence
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Wavering of rank actions
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac
open DG _root_.CategoryTheory

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

lemma DG.Mist.noNeg {D : DGCat.{0}} [Stable D] (m : Mist)
    {x y} (h : D.NoNeg x y) :
    (m.s D).cat.NoNeg ((m.mist D).obj x) ((m.mist D).obj y) := by
  rw [DGCat.noNeg_shift] at h ⊢
  intro n hn
  obtain ⟨i⟩ := (m.melt D).exact.shift y n
  have z := (m.s D).diagonal_zero (x := x) (y := D.triCat.shift y n)
    (fun f => (h n hn).allEq f 0)
  exact ⟨fun f g => (cancel_mono i.inv).mp ((z (f ≫ i.inv)).trans (z (g ≫ i.inv)).symm)⟩

namespace DG.Db
lemma fog_records [Law] {H : Ac.{0}} [Abel H] [Measured H] [QLinear H] (m : Mist) :
    Records (embed H) (m.MixReturns (embed H)) := by
  let c := Law.control H (m.s (Db H)).cat
  have n (F G) (f : m.MixReturns (embed H) F) (g : m.MixReturns (embed H) G)
      (x y : H) : (m.s (Db H)).cat.NoNeg (F.ob ((up H).obj x)) (G.ob ((up H).obj y)) := by
    obtain ⟨a,⟨i⟩⟩ := f x
    obtain ⟨b,⟨j⟩⟩ := g y
    exact (m.noNeg ((price H).noNeg_heart (unit H a) (unit H b))).of_iso i.symm j.symm
  exact ⟨fun f g => c.ext (n _ _ f g), fun f g t =>
    c.lift_app (n _ _ f g) _ fun u => t.natural (.ofCat u)⟩
end DG.Db

abbrev Store.haze (S : Store.{0}) [DirectedStore S] : Mist :=
  ⟨S.Region,S.tails,inferInstance,inferInstance⟩

namespace Stock

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] {S : Store}
  (W : Stock A S) [W.Sound]
  (z : W.A.Zoom (len A))
  (q : W.F.Scales 1)

open Filter

include q

lemma oscillate {a b} (h : len A a = len A b) :
    ∃ t : ∀ x, S.Region → IsoA (z.act (W.F x) a) (z.act (W.F x) b),
      ∀ {x y} (f : W.arr x y), ∀ᶠ r in S.tails,
        z.act.map f (aid a) ≫ₐ (t y r).hom = (t x r).hom ≫ₐ z.act.map f (aid b) := by
  have e (r) : ∃ e : IsoA (W.F a) (W.F b),
      S.Tiny r → W.stored.Supports (⊤ \ r) e.hom := by
    by_cases k : S.Tiny r
    · obtain ⟨_,i,-⟩ := (W.deep q).iso (S.bank_top.sdiff k) h
      exact ⟨_, fun _ => i⟩
    · obtain ⟨i,-⟩ := (W.deep q).iso S.bank_top h
      exact ⟨i, fun m => (k m).elim⟩
  choose e p using e
  refine ⟨fun x r => (z.zip.move x a).trans ((W.A.wlIso x (e r)).trans (z.zip.move x b).symm), ?_⟩
  intro x y f
  filter_upwards [S.eventually_tiny,W.stored.eventually_supports f] with r k w
  apply (z.zip.move y b).hom_isIso.cancel_right.mp
  simp only [IsoA.trans_hom, IsoA.symm_hom, Active.wlIso_hom, Mor.seq_assoc,
    IsoA.inv_hom,Mor.seq_aid,z.wr, raₐ% IsoA.inv_hom]
  have d := w.commute (p r k) disjoint_sdiff_self_right
  unfold Active.Commute at d
  rw [raₐ% z.wr,d]


variable [DirectedStore S]

lemma wavering : S.haze.Wavering z.act := by
  intro a b h
  let B := z.act.right a
  let C := z.act.right b
  obtain ⟨t,e⟩ := W.oscillate z q h
  choose g n using W.essSurj
  let i x := (n x).some
  refine ⟨fun x r => (B.iso (i x)).symm.trans ((t _ r).trans (C.iso (i x))), fun {x y} f => ?_⟩
  refine (e ((i x).hom ≫ₐ f ≫ₐ (i y).inv)).mono fun r k => ?_
  change B.map _ ≫ₐ _ = _ ≫ₐ C.map _ at k ⊢
  apply (B.iso (i x)).hom_isIso.cancel_left.mp
  simp only [IsoA.trans_hom,IsoA.symm_hom,Mor.seq_assoc,raₐ% IsoA.hom_inv]
  simp only [AF.iso_hom,AF.iso_inv]
  rw [← raₐ% AF.map_seq,← raₐ% AF.map_seq,Mor.seq_assoc,raₐ% k,
    ← AF.map_seq,Mor.seq_assoc,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid,AF.map_seq]

lemma cloudy [Db.Law] (p : Play (Db W.C) A)
    (m : z.act.ModData p.action (Db.embed W.C)) : S.haze.Cloudy p.obj :=
  S.haze.cloudy _ p _ m (Db.fog_records _) (W.wavering z q)

end Stock
end OAI.NumberTheory.Langlands
