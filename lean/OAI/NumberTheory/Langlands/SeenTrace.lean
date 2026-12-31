module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze

import OAI.NumberTheory.Langlands.TrialBasic
import OAI.NumberTheory.Langlands.UFrame.BlendWindow

/-!
# Obtaining constant-voice trace laws back in the vertical sky
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

variable [Wires.ExtensionKit.{0,0}]
    {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S}
    {M : PackOn B K} {G H : Stock K.op S} {P : WireSys K}
    {E R : Cloud} {V : K → Type} {I : Type}
    (g : Console M.op P.op G)

open Depths

lemma _root_.OAI.NumberTheory.Langlands.Cloud.Emb.sub_D (e : E.Emb R) (d c : ℝ) (X : E.N) :
    e.sub (D c (E.W.eval d X)) = D c (R.W.eval d (e.F X)) := by
  rcases le_total c d with h|h
  · rw [← E.W.down_ker h, e.sub_ker, e.arr_down, R.W.down_ker]
  · have H (U : Cloud) (Y : U.N) : D c (U.W.eval d Y) = ⊥ :=
      bot_unique ((D_anti h _).trans (U.W.killed_eval d Y).le)
    rw [H,H,e.sub_bot]

namespace Weather
private def sheet (F : AF K.op E.N) (d : ℝ) :=
  reverse (F.seq (E.W.eval d)).rankPP.toRawPP

private def turn (F : AF K.op E.N) (e : E.Emb R) (d : ℝ) :
    (sheet F d).Hom (sheet (F.seq e.F.toAF) d) where
  app p := e.sub p
  app_top := e.sub_bot ..
  app_bot := e.sub_top ..
  app_sup p q := e.sub_inf p q
  app_inf p q := e.sub_sup p q
  app_map f p := by
    have h := e.sub_pull ((E.W.eval d).map (F.map f.op)) p
    rw [e.arr_eval] at h
    exact h
  app_pre f p := by
    have h := e.sub_push ((E.W.eval d).map (F.map f.op)) p
    rw [e.arr_eval] at h
    exact h

private def read (F : AF K.op E.N) (d : ℝ)
    (v : ∀ {Y}, V Y → Sb (E.W.eval d (F Y.op))) (a : I → ℝ)
    {X} (t : PPTrial V I X) : Sb (E.W.eval d (F X.op)) :=
  t.read (S := sheet F d) v (fun j => D (d - a j) _)

private lemma trace_emb {F : TFun K.op E.N} (w : Weather G H E F) (e : E.Emb R)
    (d : ℝ) (p : ∀ {Y}, V Y → P.pred Y) (a : I → ℝ)
    {X} (t : PPTrial V I X)
    (v : ∀ {Y}, V Y → Sb (R.W.eval d (e.F (F Y.op))))
    (hv : ∀ {Y} (i : V Y), e.sub (w.cut d (bare g (p i))) = v i) :
    w.trace g d t p a =
      len R.C (R.W.eval d (e.F (F X.op))) -
        (len R.C).sb (read (F.toAF.seq e.F.toAF) d v a t) := by
  have h : e.sub (read F.toAF d (fun i => w.cut d (bare g (p i))) a t) =
      read (F.toAF.seq e.F.toAF) d v a t := by
    apply (turn F.toAF e d).app_read_of
    · exact hv
    · exact fun _ => e.sub_D ..
  rw [← h, e.sb_sub, ← (len R.C).sb_top, ← e.sub_top, e.sb_sub, (len E.C).sb_top]
  rfl

end Weather

namespace Stage.Score

variable [Serre.Available.{0}] [Brew]
    {σ : SpoolData K.op} {s : Stage σ S} {O : Orchestra σ G H} {p : s.Score O.motif}
    {k : Sky s G H} {r : Tie G H} (hc : p.Covered r k)
    {F : TFun K.op E.N} {w : Weather G H E F} {v : O.motif.Voice E F}
    (hv : O.Sings w v)

include hc hv

lemma Covered.cut_le (d : ℝ) {X} (a b : Sb (G.F X)) :
    k.w.cut d a ≤ k.w.cut d b ↔ w.cut d a ≤ w.cut d b := by
  obtain ⟨e,he⟩ := hc.rays (fun _ => w) (fun _ => v) (fun _ => hv)
  rw [← e.emb.sub_le_sub, he.cut, he.cut, ← (s.U.bdiag E).sub_le_sub
      (p := w.cut d a), s.U.bdiag_sub, s.U.bdiag_sub]
  rfl

lemma Covered.trace (d : ℝ) {X} (t : PPTrial V I X)
    (q : ∀ {Y}, V Y → P.pred Y) (a : I → ℝ) :
    k.w.trace g d t q a = w.trace g d t q a := by
  obtain ⟨e,he⟩ := hc.rays (fun _ => w) (fun _ => v) (fun _ => hv)
  refine Eq.trans (Weather.trace_emb g k.w e.emb d q a t _ (fun _ => he.cut ..)) ?_
  exact (Weather.trace_emb g w (s.U.bdiag E) d q a t _ (fun _ => s.U.bdiag_sub ..)).symm

end Stage.Score

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
