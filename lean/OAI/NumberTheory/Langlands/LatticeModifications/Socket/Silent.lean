module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scorch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! Spark invariant under exposure, for cuts silent to the spectator. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Socket

open scoped Ac
open PIT

variable {B : Bench} (s : Socket B) {X Y Z D E : B.N}

abbrev Watch := AT (AF.id s.H.C) (AF.id s.H.C)

def Whisk (τ : s.Watch) :=
  ∀ X Y, s.eye.active.wr (τ.app (s.eye.eval X)) Y = τ.app _

def Silent (S : s.Jar X) :=
  ∀ {Y Z} (f : Mor (s.eye.eval Y) (s.eye.eval Z)), f.IsIso →
    (s.eye.active.wl X f).push (s.rcyl Y S) = s.rcyl Z S

private lemma respects {S : s.Jar X} (h : s.ctrl.Supports ⊥ S)
    (f : Mor (s.eye.eval Y) (s.eye.eval Z)) :
    (s.eye.active.wl X f).push (s.rcyl Y S) ≤ s.rcyl Z S := by
  have w : s.fit.port.active.wl X f = s.eye.active.wl X f := by rw [Active.wl,s.fit.wr]; rfl
  rw [← w]
  exact s.ctrl.apart h (s.ctrl.stored.supports_top f) disjoint_bot_left

lemma silent_supported {S : s.Jar X} (h : s.ctrl.Supports ⊥ S) : s.Silent S := by
  rintro Y Z f ⟨g,_,r⟩
  refine le_antisymm (s.respects h _) ?_
  have t := (s.eye.active.wl X f).push_mono (s.respects h g)
  rwa [← Mor.seq_push,← Active.wl_seq,r,Active.wl_aid,Mor.aid_push] at t

lemma silent_top : s.Silent (⊤ : s.Jar X) :=
  s.silent_supported (fun _ _ _ => (RawPP.Hom.wireSb_top _).trans
    (RawPP.Hom.wireSb_top _).symm)

lemma Silent.sup {S T : s.Jar X} (h : s.Silent S) (k : s.Silent T) :
    s.Silent (S ⊔ T) := by
  intro Y Z f r
  rw [s.rcyl_sup,Mor.push_sup,h f r,k f r,s.rcyl_sup]

lemma silent_clock {τ : s.Watch} (w : s.Whisk τ)
    {S : s.Jar X} (h : s.Silent S) :
    s.Silent ((τ.app (s.eye.eval X)).push S) := by
  intro Y Z f r
  rw [s.rcyl_push,w,← Mor.seq_push]
  have n : τ.app _ ≫ₐ s.eye.active.wl X f = s.eye.active.wl X f ≫ₐ τ.app _ :=
    (τ.natural _).symm
  rw [n,Mor.seq_push,h f r,s.rcyl_push,w]

private lemma unit (S : s.Jar X) :
    (s.eye.eval.map (tRUnit X).hom).push (s.rcyl (tUnit _) S) = S :=
  s.port.ten.cyl_unit S

private lemma left {S : s.Jar X} (h : s.Silent S) {f : Coin B D} (r : f.IsIso) :
    (s.eye.map (pocket X f)).push S = s.rcyl D S := by
  rw [pocket,Bench.Eye.map_seq,Bench.Eye.map_passive,Bench.Eye.map_wl]
  conv_lhs => arg 2; rw [← s.unit S]
  rw [← Mor.seq_push,← Mor.seq_assoc,← AF.map_seq,IsoA.hom_inv,AF.map_aid,Mor.aid_seq]
  exact h _ (s.eye.view.map_isIso r)

private lemma right {S : s.Jar Z} (h : s.Silent S) {f : ReturnCoin B E} (r : f.IsIso) :
    (s.eye.map (redeem Z f)).pull S = s.rcyl E S := by
  have a : (s.eye.map (redeem Z f)).push (s.rcyl E S) = S := by
    rw [redeem,Bench.Eye.map_seq,Bench.Eye.map_wl,Bench.Eye.map_passive,Mor.seq_push,
      h (s.eye.map f) (s.eye.view.map_isIso r), s.unit]
  exact (congrArg _ a.symm).trans
    ((s.eye.view.map_isIso (redeem_iso Z r)).monic.pull_push _)

lemma silent_score (m : Mor (X ⊗ₒ Y) Z)
    {c : Coin B Y} {f : Mor D (Y ⊗ₒ E)} (r : Exposes c f)
    {S : s.Jar X} {T : s.Jar Z} (h : s.Silent S) (k : s.Silent T) :
    gap ((s.eye.map (spend m c)).push S) T = s.spark m f S T := by
  obtain ⟨i,o,rfl,l,t⟩ := r
  rw [spend_cash,Bench.Eye.map_seq,Mor.seq_push,s.left h l,Bench.Eye.map_seq,
    Mor.seq_push,Mor.gap_gc,s.right k t]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Socket
