module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageCore
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blend
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt
import OAI.NumberTheory.Langlands.AcReassociation
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.LatticeModifications.CubeDepot
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.LatticeModifications.CubeIssue
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Turnstile

Cost of coin action on free cuts is computed before exposing.
We work just with rich observation: no powered extension hypothesis
on the full abelian category needed here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp

open scoped Ac

variable {B : Bench} {X Y Z D E : B.N} {p : Lamp B}

/-- Right cylinders preserve exactness on wire arrows. -/
theorem wr_exact {f : Mor (p.eval X) (p.eval Y)} {g : Mor (p.eval Y) (p.eval Z)}
    (h : f.range = g.ker) (D) :
    (p.eye.active.wr f D).range = (p.eye.active.wr g D).ker := by
  apply (len_faithful _).sb_eq
  · rw [Mor.range_le_ker_iff,← p.eye.active.wr_seq,
      Mor.range_le_ker_iff.mp h.le,p.eye.active.wr_zero]
  apply add_right_cancel (b := (len _).rk (p.eye.active.wr g D))
  rw [Length.ker_add_rk]
  change (len _).rk _ + _ = _
  rw [p.eye.rk_wr,p.eye.rk_wr,← add_mul,Length.rk,h,
    Length.ker_add_rk,p.eye.len_eval,p.eye.len_eval,B.rank_tensor,mul_assoc]

theorem wr_range (rich : p.eye.Rich) (f : B.Arr X X) (Y) :
    p.wr (p.eye.map f).range Y = (p.eye.active.wr (p.eye.map f) Y).range := by
  classical
  have h : ∃ g : B.Arr X X, (p.eye.map g).range = (p.eye.map f).range := ⟨_,rfl⟩
  obtain ⟨g,t⟩ := rich.rows _ (p.eye.map f).range.proj
  rw [Sb.ker_proj] at t
  rw [wr,dite_eq_left h,p.eye.map_wr]
  exact (wr_exact (h.choose_spec.trans t.symm) _).trans (wr_exact t.symm _).symm

theorem pass {S : p.Cut X} (rich : p.eye.Rich) (h : p.Free S) (g : B.Arr Y Z) :
    (p.eye.map (B.A.wl X g)).push (p.wr S Y) ≤ p.wr S Z := by
  obtain ⟨d,hd,gd⟩ := B.s.exists_tiny g
  obtain ⟨f,rfl,hf⟩ := h _ (B.S.bank_top.sdiff hd)
  rw [wr_range rich,wr_range rich,← p.eye.map_wr,← p.eye.map_wr,← Mor.range_seq,
    ← p.eye.map_seq,(hf.commute gd disjoint_sdiff_self_left).eq,p.eye.map_seq,
    Mor.range_seq]
  exact Mor.push_le_range ..


/-- Active insertion arrow. -/
def take (g : Coin B Y) (f : Mor (X ⊗ₒ Y) Z) : B.Arr X Z :=
  B.F.map (tRUnit X).inv ≫ₐ B.A.wl X g ≫ₐ B.F.map f

/-- Factor by exposure, with two cylinder legs. -/
theorem take_cash
    (x : Mor D (Y ⊗ₒ E)) (f : Mor (X ⊗ₒ Y) Z) (i o) :
    take (cash x i o) f =
      B.F.map (tRUnit X).inv ≫ₐ B.A.wl X i ≫ₐ
        B.F.map (Palet.plug x f) ≫ₐ
        B.A.wl Z o ≫ₐ B.F.map (tRUnit Z).hom := by
  have key :
      B.A.wl X (B.A.wl Y o) ≫ₐ
        B.F.map (X ◁ₐ (tRUnit Y).hom) ≫ₐ B.F.map f =
      B.F.map (tAssoc ..).inv ≫ₐ B.F.map (f ▷ₐ E) ≫ₐ
        B.A.wl Z o ≫ₐ B.F.map (tRUnit Z).hom := by
    apply (B.F.map_isIso (tAssoc ..).hom_isIso).cancel_left.mp
    have e : (tAssoc X Y (tUnit _)).hom ≫ₐ X ◁ₐ (tRUnit Y).hom ≫ₐ f =
        f ▷ₐ tUnit _ ≫ₐ (tRUnit Z).hom := by strings
    rw [← raₐ% B.A.wl_assoc,← B.F.map_seq,← B.F.map_seq,e,B.F.map_seq,
      raₐ% B.A.wl_natural,← raₐ% B.F.map_seq,← raₐ% B.F.map_seq]
    simp
  simp only [take,cash,B.A.wl_seq,B.A.wl_passive,Palet.plug,B.F.map_seq,Mor.seq_assoc,key]


theorem pass_iso (g : B.Arr Y Z) (hg : g.IsIso) :
    (p.eye.map (B.A.wl X g)).IsIso :=
  p.eye.view.map_isIso (B.A.wlIso _ hg.iso).hom_isIso

theorem pass_eq {S : p.Cut X} (rich : p.eye.Rich) (h : p.Free S)
    {g : B.Arr Y Z} (hg : g.IsIso) :
    (p.eye.map (B.A.wl X g)).push (p.wr S Y) = p.wr S Z := by
  refine le_antisymm (pass rich h _) ?_
  have z := (p.eye.map (B.A.wl X g)).push_mono (pass rich h hg.iso.inv)
  rw [← Mor.seq_push, ← p.eye.map_seq, ← B.A.wl_seq] at z
  have e : hg.iso.inv ≫ₐ g = aid _ := hg.iso.inv_hom
  simpa only [e, B.A.wl_aid,p.eye.map_aid,Mor.aid_push] using z

/-- Measure cost at free cuts by the passive arrow. -/
theorem expose_gap (rich : p.eye.Rich) (l : p.Lit)
    {g : Coin B Y} {x : Mor D (Y ⊗ₒ E)}
    (ex : Exposes g x)
    {S : p.Cut X} {T : p.Cut Z} (hs : p.Free S) (ht : p.Free T)
    (f : Mor (X ⊗ₒ Y) Z) :
    gap ((p.eye.map (take g f)).push S) T =
      l.palet.cost (p.wr S D) (Palet.plug x f) (p.wr T E) := by
  obtain ⟨i,o,rfl,hi,ho⟩ := ex
  have leg : (p.eye.map (B.F.map (tRUnit X).inv)).push S = p.wr S _ :=
    (l.palet.runit S).inv.eq
  let out := p.eye.map (B.A.wl Z o) ≫ₐ p.eye.map (B.F.map (tRUnit Z).hom)
  have ho' : out.IsIso := (pass_iso o ho).seq
    (p.eval.map_isIso (tRUnit Z).hom_isIso)
  have e : out.pull T = p.wr T E := by
    have t : out.push (p.wr T E) = T := by
      rw [Mor.seq_push, pass_eq rich ht ho]
      exact (l.palet.runit T).eq
    exact (congrArg out.pull t.symm).trans (ho'.monic.pull_push _)
  rw [take_cash]
  simp only [p.eye.map_seq]
  rw [Mor.seq_push, leg, Mor.seq_push, pass_eq rich hs hi,
    Mor.seq_push, Mor.gap_gc, e, gap_eq]
  rfl


open Supply.Insert

/-- Microscope representative: one passive multiplier with identical
cost on every free test. -/
def Seal (l : p.Lit) (g : Coin B Y) (x : Spigot Y) : Prop :=
  ∀ {X Z} {S : p.Cut X} {T : p.Cut Z}, p.Free S → p.Free T →
    ∀ f : Mor (X ⊗ₒ Y) Z,
      gap ((p.eye.map (take g f)).push S) T = l.palet.fee x S f T

theorem issue_seal (rich : p.eye.Rich) (l : p.Lit)
    {g : Coin B Y} {t : Mor D (Y ⊗ₒ E)}
    (turn : TurnedVia g t) (fl : l.palet.Floats E) :
    ∃ x : Spigot Y, l.palet.Reads E t x ∧ Seal l g x := by
  obtain ⟨_,v,hv,ex⟩ := turn
  obtain ⟨x,A,hA,i,j,k⟩ := Palet.wrap _ t v fl.absorb
  refine ⟨x, ⟨v,hv,A,hA,i,j,k⟩, ?_⟩
  intro X Z S T hs ht f
  let G := l.palet
  rw [expose_gap rich l ex hs ht f]
  change G.cost (G.wr S _) _ (G.wr T _) = G.fee x S f T
  have z : G.rank A = 1 := hA
  rw [← mul_one (G.cost ..), ← z, ← G.cost_wr]
  symm
  let out := j.trans (tAssoc ..).symm
  apply ((G.wl_wr S i.hom_isIso).seq (G.assoc_wr_wr ..).inv).cost
    ((G.wl_wr T out.hom_isIso).seq (G.assoc_wr_wr ..).inv)
  dsimp only [Palet.plug,through,out,IsoA.trans,IsoA.symm]
  trans X ◁ₐ (x.val ≫ₐ Y ◁ₐ j.hom ≫ₐ (tAssoc ..).inv) ≫ₐ
        X ◁ₐ (tAssoc ..).hom ≫ₐ (tAssoc ..).inv ≫ₐ f ▷ₐ _ ≫ₐ
        Z ◁ₐ (tAssoc ..).inv ≫ₐ (tAssoc ..).inv
  · strings
  · rw [k]
    strings

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp
