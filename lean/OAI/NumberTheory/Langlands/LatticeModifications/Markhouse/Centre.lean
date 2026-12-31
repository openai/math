module

public import OAI.NumberTheory.Langlands.LatticeModifications.Markhouse.Span.Angle
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Torch
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TellerRetake

/-!
# Station reuse of ordinary words

Two computations used at Sleeve-W:
ordinary mark reuse on increasing the deck,
and literal preservation of marked coordinates across Sleeve.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Markhouse

open PIT Supply Emission Filter
open scoped Ac

private lemma grow {k l : Kit} (h : k ≤ l) {A b} (m : k.Marked A b) (u : A ⊆ k.tokens) :
    l.Marked A b := by
  refine ⟨m.subset, fun a ha t ht => ?_⟩
  unfold Kit.score
  rw [← h.2 a (u (Finset.mem_sdiff.mp ha).1), ← h.2 t (u (m.subset ht))]
  exact m.before a ha t ht

variable {I : Type} {T : Theme I} {K : Ac.{0}} [Tensor K]

/-- On enlarging records, reusable ordinary mark and same cuts at that ordinary word. -/
theorem centre {x : Years K T} {U : UFrame I} {F : Face} {m n : T.Records} {r}
    {p s d d'} (a : x.Age U p s d F m) (b : x.Age U p s d' F n)
    (e : Theme.Records.Augment U F m F n r)
    {t : XP.Narrow x}
    (align : ∀ᶠ i in U.f, (t i).Aligns F (m i) (n i))
    {v A z} (h : OrdMark (m.station U F) v A z) :
    OrdMark (n.station U F) v A z ∧
    ∀ᶠ i in U.f,
      (x.machine m).V i (A i) = (x.machine n).V i (A i) ∧
      ∀ c k, HEq ((t i).cut (m i) c k (A i)) ((t i).cut (n i) c k (A i)) := by
  let hm : ∀ᶠ i in U.f, A i ⊆ (m.kit i).tokens := h.allowed.valid
  constructor
  · have sub := e.kit b.sound
    refine {
      white := h.white
      width := { h.width with }
      allowed := ⟨(hm.and sub).mono (fun _ a => a.1.trans a.2.1), h.allowed.fits⟩
      marked := ?_
      gate := h.gate
      trim := h.trim
      plain := h.plain }
    exact ((hm.and sub).and h.marked).mono fun _ data =>
      ⟨grow data.1.2 data.2.1 data.1.1,data.2.2⟩
  · have fits : ∀ᶠ i in U.f, (A i).Fits F := h.allowed.fits
    have plain : ∀ᶠ i in U.f, (A i).Plain := h.plain
    filter_upwards [a.stocks,a.sound,b.sound,e.enlarges,hm,fits,plain,align] with
      i s ha hb e u f p h
    exact ⟨(s.covers _ _ ha hb e).obj (.deg u), fun c k => h.heq _ _ _ u f p⟩

namespace Span.Angle

def SameFrame (M : Machine I) (R : M.Revision) (i : I)
    (b b' : Pkt (M.N i) Grade) :=
  b = b' ∧
  ∀ j : b.idx,
    M.V i (word (b.term j)) = (M.revise R).V i (word (b.term j)) ∧
    ArrowEq (M.orient i (b.term j)) ((M.revise R).orient i (b.term j)) ∧
    ArrowEq (M.into i b j) ((M.revise R).into i b j)

variable [Serre.Available.{0}] {P : Span K T} {c : Seal.Mode} (a : P.Angle c)

/-- On the marked packet, even its actual coordinate arrows
(through the auxiliary and braid) are preserved.

Same appointment as `dollar` in `Span/Angle/Flash`;
proof based on that one. -/
theorem coordinates (b : P.left.bill.Cast) (m : P.y.StampAE P.U P.F P.m P.n)
    (p : P.left.bill.test.Packet) (v) :
    ∀ᶠ i in P.U.f, SameFrame P.left.M P.right.M.R i
      ((P.left.bill.plate v p.val).box i)
      ((P.right.bill.plate (a.j.obj v) (a.here p).val).box i) := by
  have c : ∀ᶠ i in P.U.f,
      (P.left.M.R i).Covers (P.right.M.R i) (P.left.H.st.K i).tokens :=
    a.incl.covers
  have h := (b.marked v p).toClear.holds
  apply (c.and (m.and h)).mono
  intro i s
  have t : Reprint P.left.M P.right.M.R i _ := ⟨s.1⟩
  constructor
  · exact congrArg
      (fun q => (Pkt.mul q ((P.left.bill.grove.sheet v).box i)).mul (p.val.box i))
      s.2.1
  intro j
  exact ⟨t.V (Reprint.housed_word (s.2.2 j)),t.orient (s.2.2 j),
    Machine.same_into s.1 s.2.2 j⟩

end Span.Angle

end OAI.NumberTheory.Langlands.LatticeModifications.Markhouse
