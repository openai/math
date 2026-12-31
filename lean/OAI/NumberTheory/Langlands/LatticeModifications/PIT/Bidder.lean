module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterDraft
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Drawer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.StorageLiberate
import OAI.NumberTheory.Langlands.BenchLiberate
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Bidding on a solution

Take a supported column presenting precisely the solution cut.
Liberate it to a passive trim. The spectator carries the stated
price since free prices can be moved off its support. Therefore
the trim has exactly the deficit asked for.
Turn and empty the trim in reverse, so the issued coin factors
through the original column, not merely some translate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Insert
open scoped Ac

variable {B : Bench} {p : Lamp B} {X Y Z D E : B.N} {r : B.S.Region}

private theorem redeem_pair (a : ReturnCoin B D) (b : ReturnCoin B E) :
    redeem Y (redeem E a ≫ₐ b) =
      B.F.map (tAssoc Y E D).inv ≫ₐ redeem (Y ⊗ₒ E) a ≫ₐ redeem Y b := by
  rw [← Mor.seq_assoc,← redeem_assoc_inv]
  simp only [redeem,B.A.wl_seq,Mor.seq_assoc]

private theorem redeem_pair_slide (f : Mor X (Y ⊗ₒ E))
    (a : ReturnCoin B D) (b : ReturnCoin B E) :
    B.F.map (f ▷ₐ D ≫ₐ (tAssoc _ _ _).hom) ≫ₐ redeem Y (redeem E a ≫ₐ b) =
      redeem X a ≫ₐ B.F.map f ≫ₐ redeem Y b := by
  rw [redeem_pair,raₐ% redeem_natural]
  simp only [B.F.map_seq,Mor.seq_assoc]
  rw [← raₐ% B.F.map_seq _ (IsoA.inv _),IsoA.hom_inv,B.F.map_aid,Mor.aid_seq]

private theorem bid_turn (s : Spigot.Supply B.rank) (hr : B.S.Bank r)
    (q : B.Arr Y Y) (hq : B.s.Supports r q)
    (u : IsoA (B.F (tUnit B.N)) (B.F E)) (hu : B.s.Supports r u.hom)
    (rank : B.rank E = 1)
    (f : Mor (Y ⊗ₒ E) (Y ⊗ₒ E)) (e : B.F.map f = B.A.openR u q) :
    ∃ c : Coin B Y, TurnedVia (c ≫ₐ q) f ∧ B.s.Supports r (c ≫ₐ q) := by
  let X := Y ⊗ₒ E
  obtain ⟨v,t⟩ := s X
  obtain ⟨i,h⟩ := B.iso_bank hr (B.rank_unit.trans t.rank.symm)
  let c := i.hom ≫ₐ B.F.map v.val ≫ₐ redeem X i.inv ≫ₐ redeem Y u.inv
  have l : B.s.Supports r c :=
    h.seq ((B.s.supports_passive ..).seq
      (((h.inv.wl X).seq (B.s.supports_passive ..)).seq
        ((hu.inv.wl Y).seq (B.s.supports_passive ..))))
  refine ⟨c,⟨rank,v,t,
    i.hom,redeem E i.inv ≫ₐ u.inv,?_,i.hom_isIso,
    (redeem_iso _ i.inv_isIso).seq u.inv_isIso⟩,l.seq hq⟩
  change _ = i.hom ≫ₐ B.F.map (through f v.val) ≫ₐ redeem Y _
  rw [through,B.F.map_seq]
  simp only [Mor.seq_assoc]
  rw [redeem_pair_slide,e]
  have k : redeem Y u.inv = (B.A.addIso u Y).inv := rfl
  simp only [c,k,Active.openR,Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid]
  rfl

theorem range_open (p : Lamp B) (u : IsoA (B.F (tUnit B.N)) (B.F E))
    (q : B.Arr X Y) :
    (p.eye.map (B.A.openR u q)).range =
      (p.eye.map (B.A.addIso u Y).hom).push (p.eye.map q).range := by
  rw [Active.openR,p.eye.map_seq,Mor.Epic.range_seq,p.eye.map_seq,Mor.range_seq]
  exact (p.eye.view.iso _).inv_epic

theorem wr_addIso (b : p.Good)
    (u : IsoA (B.F (tUnit B.N)) (B.F E))
    {U : p.Cut Y} (h : p.Free U) :
    p.wr U E = (p.eye.map (B.A.addIso u Y).hom).push U := by
  obtain ⟨r,t,v⟩ := B.s.exists_tiny u.hom
  obtain ⟨q,rfl,k⟩ := h _ (B.S.bank_top.sdiff t)
  rw [b.bright.wr_range_map,← range_open,B.A.openR_of_commute u
    (k.commute v disjoint_sdiff_self_left)]

theorem bid (a : Furnished p) (hr : B.S.Bank r)
    {U V : p.Cut Y} (h : p.Free U) (e : V ≤ U) (k : Drawer r V) :
    ∃ w : TokenBid Y, w.Paid p U r ∧
      w.loss p U = p.gap U V ∧
      (p.eye.map w.coin).range ≤ V := by
  obtain ⟨q,hq,rfl⟩ := k.endo hr a.rich
  obtain ⟨E,u,d,b,f,of⟩ := Bench.HasSpread.one a.spread hr hq
  obtain ⟨c,t,v⟩ := bid_turn a.supply hr q hq u b d f of
  let i := p.eye.map (B.A.addIso u Y).hom
  have g := wr_addIso a.toGood u h
  have z : (p.eval.map f).range = i.push (p.eye.map q).range := by
    rw [← p.eye.map_passive,of,range_open]
  have y : (p.eye.map (c ≫ₐ q)).range ≤ (p.eye.map q).range := by
    rw [p.eye.map_seq]
    exact Mor.range_seq_le ..
  refine ⟨⟨⟨E,f⟩,_⟩,⟨?_,t,y.trans e,v⟩,?_,y⟩
  · change (p.eval.map f).range ≤ p.wr U E
    rw [z,g]
    exact i.push_mono e
  · change p.gap (p.wr U E) (p.eval.map f).range = _
    rw [z,g]
    exact p.gap_push_monic (p.eye.view.iso _).hom_monic ..

theorem drawer_of_free (hr : B.S.Bank r) {U : p.Cut Y} (h : p.Free U) :
    Drawer r U := by
  obtain ⟨f,e,k⟩ := h _ hr
  exact ⟨_,f,k,e⟩

theorem free_top : p.Free (⊤ : p.Cut Y) := by
  intro r _
  exact ⟨_,by simp,B.s.supports_aid ..⟩

theorem bid_lead (a : Furnished p) (hr : B.S.Bank r)
    {f : B.Arr X Y} {d : B.Arr Z Y}
    (hf : B.s.Supports r f) (hd : B.s.Supports r d) :
    ∃ (w : TokenBid X) (t : Coin B Z), w.Paid p ⊤ r ∧
      w.loss p ⊤ ≤ p.ν (p.eye.map d).range.quot ∧
      B.s.Supports r t ∧ p.eye.map (w.coin ≫ₐ f) = p.eye.map (t ≫ₐ d) := by
  have k : Drawer r (p.eye.map d).range := ⟨_,_,hd,rfl⟩
  obtain ⟨w,h,l,g⟩ := bid a hr free_top le_top (k.pull hr a.rich hf)
  rw [← Mor.push_le_iff,← Mor.range_seq,← p.eye.map_seq] at g
  obtain ⟨t,v,e⟩ := Drawer.factor hr a.rich (h.2.2.2.seq hf) hd g
  rw [← p.eye.map_seq] at e
  refine ⟨w,t,h,?_,v,e.symm⟩
  rw [l,← p.gap_gc,← p.gap_top]
  exact p.gap_mono le_top _

theorem TokenBid.coker_le (a : p.Good) (w : TokenBid X) {U : p.Cut X} {r}
    (h : w.Paid p U r) :
    p.ν (w.given p).quot ≤ p.ν U.quot + w.loss p U := by
  rw [← p.gap_top,← p.gap_top]
  refine (p.gap_triangle ⊤ (w.goal p U) (w.given p)).trans (add_le_add ?_ le_rfl)
  have d := a.ν_defect_wr ⊤ U w.aux
  rw [a.bright.wr_top,h.2.1.1,mul_one] at d
  exact d.le

theorem TokenBid.coker_top (a : p.Good) (w : TokenBid X) :
    p.ν (w.given p).quot = w.loss p ⊤ := by
  rw [← p.gap_top]
  change _ = p.gap (p.wr ⊤ _) _
  rw [a.bright.wr_top]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
