module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidenBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Bracket
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-!
# Widening against horizontal motion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

open PIT Supply Filter _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J}
    [Serre.Available.{0}]
    [SpanLaw] [DayLaw] [SealLaw]
    {P : PairYears K S} {r t : ℝ} {p : P.yr.Buttons} {s : ℕ → ℕ} {c : Seal.Mode}
    {F G : Face} {m n : S.Records}
    (w : P.Spans U r)

include w

lemma Spans.bracket (h : P.Both U p s F m) (c) :
    (P.yr.plate U c F m).Bracket (P.wide.plate U c F m) c r (P.widen U c F m) :=
  let a := h.yr.choose_spec.lights c
  let b := h.wide.choose_spec.lights c
  ⟨SpanLaw.widens w h c,
    ⟨a.ready.anchored c, a.staffed⟩, ⟨b.ready.anchored c, b.staffed⟩⟩

lemma Spans.passport (h : P.Both U p s F m) (c) :
    (P.yr.venue U c F m).Passport (P.wide.venue U c F m) (.id _) r (P.widen U c F m) :=
  (w.bracket h c).passport

lemma Spans.next [Lab.BookLaw] (hm : P.Both U p s F m) (hn : P.Both U p s G n)
    (ha : Theme.Records.Augment U F m G n t)
    (a : (P.yr.stage U).Admits c F G n)
    (b : (P.wide.stage U).Admits c F G n) :
    P.widen U c F m ≫ P.wide.next U c F m G n =
      P.yr.next U c F m G n ≫ P.widen U c G n :=
  let i : (P.yr.stage U).Admission c F m G n t :=
    ⟨hm.yr.choose_spec.sale c hn.yr.choose_spec ha, a⟩
  let j : (P.wide.stage U).Admission c F m G n t :=
    ⟨hm.wide.choose_spec.sale c hn.wide.choose_spec ha, b⟩
  (w.bracket hm c).square (w.bracket hn c) b i.points.toPassport j.points.toPassport
    (i.includes.seeds F.plainHead.eff) i.gen j.gen

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
