module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Transceiver.Button
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Transceiver.Pipe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Array

/-!
# Coupling a cell to its output
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open ArithmeticIntersections Filter Topology Var Arith Mirror
variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
variable [U.CI] {N : Ac.{0}} [Tensor N] [TopologicalSpace G]
variable {M : ModeAlg} {π : TimeGroup G → M.Mat}
variable {b : Rack N U R} {r : Rig M b} {H : r.stage.Horizons}

namespace Transceiver

variable (t : Transceiver D π H)

variable {X : Raw U R} (s : Sheet r.stage X)
variable {J Y : Clear U R}

structure Couple (q : Sq (b.room s.w s.E) J) (L H : Sb X) : Prop where
  lo : s.reg L
  hi : s.reg H
  low : flash q.lo = s.inc.push L
  high : flash q.hi = s.inc.push H

include t in
lemma couples {L K} (le : L ≤ K) (h : s.reg L) (k : s.reg K) :
    ∃ (J : Clear U R) (q : Sq (b.room s.w s.E) J), Couple s q L K := by
  obtain ⟨T,et⟩ := t.ready.clear h
  obtain ⟨B,eb⟩ := t.ready.clear k
  refine ⟨_,.interval (T ⊓ B) B,h,k,?_,?_⟩
  · rw [Sq.interval_lo inf_le_right, flash, (amber_exact U R).sub_inf,et,eb,
      inf_eq_left.mpr ((b.roomIso ..).inv.push_mono (s.inc.push_mono le))]
    erw [← Mor.seq_push,IsoA.inv_hom,Mor.aid_push]
  · rw [Sq.interval_hi, flash, eb]
    erw [← Mor.seq_push,IsoA.inv_hom,Mor.aid_push]

omit [U.CI] in
private lemma clean_iso {X : Raw U R} (p : Socket X) (e : IsoA (amber U R p.base) X)
    (he : e.IsRefl) : (Socket.pin p.base).Clean p e.hom := by
  induction p using Socket.cases_pin
  rw [he.unique (IsoA.isRefl_refl _)]
  exact Socket.aid _

variable {s}

open Micro

/-- Clear span for the lit interval, viewed through the room isomorphism. -/
private lemma reed (q : Sq (b.room s.w s.E) J) :
    ∃ (T : Raw U R) (v : Socket T) (i : Mor T (r.stage.room s.w s.E)) (g : Mor T (amber U R J)),
      i.Monic ∧ g.Epic ∧
      v.Clean (Socket.room b s.w s.E) i ∧ v.Clean (Socket.pin J) g ∧
      flash q.hi = i.range ∧ flash q.lo = i.push g.ker ∧
      ∀ (A : t.A.Form _) (W : t.A.Form _),
        A.Segment W ((amber_exact U R).sq q) →
          Spans (A.reframe (b.roomIso s.w s.E)) W i g := by
  obtain ⟨T,h,u,k,e,rfl⟩ :
      ∃ (T : Clear U R) (h : Mor T (b.room s.w s.E)) (u : Mor T J), ∃ k e, Sq.span h u k e = q :=
    ⟨_,_,_,_,_,q.span_proj⟩
  let m := b.roomIso s.w s.E
  have c := Socket.pin_clean.mpr ⟨h,rfl⟩
  refine ⟨_,Socket.pin T,(amber U R).map h ≫ₐ m.hom,(amber U R).map u,
    ((amber_exact U R).map_monic k).seq m.hom_monic,
    (amber_exact U R).map_epic e,
    c.seq (clean_iso (Socket.room b s.w s.E) m (Socket.strict_room ..)), Socket.pin_clean.mpr ⟨u,rfl⟩,?_,?_,?_⟩
  · erw [flash, ← (amber_exact U R).sq_hi, AF.Exact.sq_span, Sq.span_hi, Mor.range_seq]
    rfl
  · erw [flash, ← (amber_exact U R).sq_lo, AF.Exact.sq_span, Sq.span_lo]
    exact (Mor.seq_push _ m.hom _).symm
  · intro A W seg
    erw [AF.Exact.sq_span] at seg
    exact Spans.reframe ⟨_,_,seg⟩ m

omit [Serre.Available.{0}] in
private lemma plain_tab {C : Ac} [Abel C] {X Y : C} (a : Tab X Y) (m : a.f.Monic) :
    a.rel.mulVal = ⊥ := by
  refine bot_unique ?_
  intro y hy
  obtain ⟨z,e,rfl⟩ := (Tab.holds ..).mp hy
  have : z = 0 := m (by simpa)
  simp [this]

variable {q : Sq (b.room s.w s.E) J} {L K : Sb X}

lemma thread (c : Couple s q L K) (m : s.inc.Monic) {j : Mor (amber U R J) (amber U R Y)}
    (mj : j.Monic) (cj : (Socket.pin J).Clean (Socket.pin Y) j) :
    ∃ R' : RelA X (amber U R Y),
      Cell s R' ∧ R'.ker = L ∧ R'.dom = K ∧ R'.range = j.range ∧
      ∀ o p x f, Fed (t.form o) (t.form p) j → t.Pipe q o x f →
        t.Button s (Socket.pin Y) p R' x f := by
  obtain ⟨T,v,i,g,im,eg,ci,cg,high,low,sp⟩ := reed (s := s) t q
  have ran : i.range = s.inc.push K := high.symm.trans c.high
  have kr : i.push g.ker = s.inc.push L := low.symm.trans c.low
  obtain ⟨f,hf⟩ : ∃ f : Mor T X, f ≫ₐ s.inc = i :=
    ⟨_, m.lift_seq i (ran.le.trans (s.inc.push_le_range K))⟩
  subst i
  let u : Tab X (amber U R Y) := ⟨T,f,g ≫ₐ j⟩
  have dom : u.rel.dom = K := by
    rw [Tab.dom]
    rw [Mor.range_seq] at ran
    exact m.push_injective ran
  have ker : u.rel.ker = L := by
    rw [Tab.ker]
    change f.push (g ≫ₐ j).ker = L
    rw [Mor.ker_seq,mj.ker,Mor.pull_bot]
    rw [Mor.seq_push] at kr
    exact m.push_injective kr
  have cell : Cell s u.rel := ⟨ker.symm ▸ c.lo,dom.symm ▸ c.hi,plain_tab u im.of_seq⟩
  refine ⟨u.rel,cell,ker,dom,?_,?_⟩
  · rw [Tab.range]
    change (g ≫ₐ j).range = _
    rw [Mor.range_seq,eg.range,Mor.push_top]
  intro o p x b0 w a
  obtain ⟨_,L,h,e,seg⟩ := a.block
  refine ⟨_,u,?_,⟨cell,cell,le_rfl,rfl,rfl⟩,h⟩
  rw [Bridges,t.output_pin,← e]
  exact ⟨_, t.form o,g,j,v,Socket.pin J,rfl,ci,cg,cj,sp L _ seg,w,a.deg⟩

end Transceiver

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
