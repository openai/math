module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Exposing a passive chip by an active coin

The chip is a spectator insertion, acting also on the spectator.
By paying to enter and exit the spectator through active isomorphisms,
we reduce its vacancy, and its accuracy carrying a cut onto a cut,
to those of a single minted coin. We can arrange the entrance
isomorphism not to interfere with the source cut and the exit
isomorphism not to interfere with the target cut.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bid

open Supply PIT
open scoped Ac

variable {B : Bench} {p : Lamp B} {X Y Z D E : B.N}

private lemma swap (h : p.Bright) (q : p.Cut X) (r : B.rank D = B.rank E) :
    ∃ i : B.Arr D E, i.IsIso ∧
      (p.eye.map (B.A.wl X i)).push (p.wr q D) = p.wr q E := by
  obtain ⟨f, rfl⟩ := h.rich.range q
  obtain ⟨u, hu, hf⟩ := p.eye.store.exists_tiny (p.eye.map f)
  obtain ⟨i, hi⟩ := B.iso_bank (B.S.bank_top.sdiff hu) r
  have hc := hf.commute (p.eye.supports_map hi) disjoint_sdiff_self_right
  refine ⟨i.hom, i.hom_isIso, ?_⟩
  rw [h.wr_range, h.wr_range, ← Mor.range_seq, p.eye.map_wl, hc.eq, ← p.eye.map_wl]
  exact (p.eye.view.map_isIso (wl_iso X i.hom_isIso)).epic.range_seq _

private lemma inlet (h : p.Bright) (q : p.Cut X) (r : B.rank D = 1) :
    ∃ i : Coin B D, i.IsIso ∧
      (p.eye.map (pocket X i)).push q = p.wr q D := by
  obtain ⟨i, hi, hi'⟩ := swap h q (B.rank_unit.trans r.symm)
  have hu : (p.eval.map (tRUnit X).inv).push q = p.wr q (tUnit B.N) := by
    calc
      _ = (p.eval.map (tRUnit X).inv).push
        ((p.eval.map (tRUnit X).hom).push (p.wr q (tUnit B.N))) := by rw [h.wr_unit]
      _ = _ := by rw [← Mor.seq_push, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_push]
  refine ⟨i, hi, ?_⟩
  rw [pocket, p.eye.map_seq, p.eye.map_passive, Mor.seq_push, hu, hi']

private lemma outlet (h : p.Bright) (q : p.Cut X) (r : B.rank D = 1) :
    ∃ i : ReturnCoin B D, i.IsIso ∧
      (p.eye.map (redeem X i)).push (p.wr q D) = q := by
  obtain ⟨i, hi, hi'⟩ := swap h q (r.trans B.rank_unit.symm)
  refine ⟨i, hi, ?_⟩
  rw [redeem, p.eye.map_seq, p.eye.map_passive, Mor.seq_push, hi', h.wr_unit]

/-- The chip with its one-unit spectator can enter the market as a coin. -/
structure Live (B : Bench) {Y D : B.N} (chip : Mor D (Y ⊗ₒ D)) : Prop where
  rank : B.rank D = 1
  turns {i : Coin B D} {o : ReturnCoin B D} :
    i.IsIso → o.IsIso → Turned (cash chip i o)

/-- A rotor followed by a split quotient gives a live chip. -/
lemma live {v : Spigot X} (hv : v.Rotor B.rank) {f : Mor X Y} {g : Mor Y X}
    (hs : g ≫ₐ f = aid Y) : Live B (v.val ≫ₐ f ▷ₐ v.carrier) := by
  let p := f ≫ₐ (tRUnit Y).inv
  refine ⟨hv.rank, fun {i o} hi ho => ?_⟩
  refine ⟨_, _, p, (tRUnit Y).hom ≫ₐ g, ?_, B.rank_unit, v, hv, ?_⟩
  · rw [Mor.seq_assoc]
    dsimp only [p]
    rw [← Mor.seq_assoc g, hs, Mor.aid_seq, IsoA.hom_inv]
  refine ⟨i, B.F.map (tLUnit _).hom ≫ₐ o, ?_, hi, (B.F.map_isIso (IsoA.hom_isIso _)).seq ho⟩
  have ht : Insert.through p v.val ≫ₐ Y ◁ₐ (tLUnit _).hom = v.val ≫ₐ f ▷ₐ v.carrier := by
    rw [Insert.through, Mor.seq_assoc, Mor.seq_assoc, tTriangle, ← wr_seq]
    simp [p]
  rw [cash, cash, Active.wl_seq, Active.wl_passive, ← ht, AF.map_seq]
  simp only [Mor.seq_assoc]

section

variable {C : Ac} [Abel C] [Measured C] {S T S' T' : C}

structure QuotesMatch (q : Sb S) (L : Mor S T) (r : Sb T)
    (q' : Sb S') (L' : Mor S' T') (r' : Sb T') : Prop where
  ker : len C L.ker.obj = len C L'.ker.obj
  hole : len C L.range.quot = len C L'.range.quot
  error : rdist (L.push q) r = rdist (L'.push q') r'

private lemma iso_rdist (e : IsoA S T) (q r : Sb S) :
    rdist (e.hom.push q) (e.hom.push r) = rdist q r := by
  refine le_antisymm (add_le_add (e.hom.gap_push q r) (e.hom.gap_push r q)) ?_
  simpa only [rdist, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push] using
    add_le_add (e.inv.gap_push (e.hom.push q) (e.hom.push r))
      (e.inv.gap_push (e.hom.push r) (e.hom.push q))

private lemma matches_of_iso {q : Sb S} {L : Mor S T} {r : Sb T}
    {q' : Sb S'} {L' : Mor S' T'} {r' : Sb T'}
    {i : Mor S' S} {o : Mor T T'}
    (hi : i.IsIso) (ho : o.IsIso)
    (hq : i.push q' = q) (hr : o.push r = r')
    (h : L' = i ≫ₐ L ≫ₐ o) : QuotesMatch q L r q' L' r' := by
  have hL : (len C).rk L' = (len C).rk L := by
    rw [h, Length.rk_epic_seq _ hi.epic, Length.rk_seq_monic _ _ ho.monic]
  constructor
  · have he := (len C).ker_add_rk L'
    rw [hL, (len C).iso hi.iso] at he
    exact add_right_cancel (((len C).ker_add_rk L).trans he.symm)
  · have he : (len C).rk L' + len C L'.range.quot = len C T' :=
      (len C).sb_add_quot L'.range
    rw [hL, ← (len C).iso ho.iso] at he
    exact add_left_cancel (((len C).sb_add_quot L.range).trans he.symm)
  · rw [h, Mor.seq_push, Mor.seq_push, hq, ← hr]
    exact (iso_rdist ho.iso ..).symm

end

lemma expose (h : p.Bright) {chip : Mor D (Y ⊗ₒ D)}
    (hc : Live B chip) (m : Mor (X ⊗ₒ Y) Z)
    (q : p.Cut X) (r : p.Cut Z) :
    ∃ g : Coin B Y, Turned g ∧
      QuotesMatch (p.wr q D) (p.eval.map (Insert.one m chip)) (p.wr r D)
        q (p.eye.map (spend m g)) r := by
  obtain ⟨i, hi, hq⟩ := inlet h q hc.rank
  obtain ⟨o, ho, hr⟩ := outlet h r hc.rank
  refine ⟨_, hc.turns hi ho, matches_of_iso
    (p.eye.view.map_isIso (pocket_iso _ hi))
    (p.eye.view.map_isIso (redeem_iso _ ho)) hq hr ?_⟩
  rw [spend_cash, p.eye.map_seq, p.eye.map_seq, p.eye.map_passive]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Bid
