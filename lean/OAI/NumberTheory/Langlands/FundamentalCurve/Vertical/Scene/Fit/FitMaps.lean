module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Fit.FitLift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Tracks
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor

/-!
# Moves lift
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
    {L M : T.Level} {a b : Mode} {S : Scene x L a} {U : Scene y M b}
    (m : Move T x y)

namespace Scene

variable [Spectrum T] [LineLiftAPI]

theorem Fit.tracks (h : S.Fit) (k : U.Fit) (hl : L ≤ M) (ha : a ≤ b) :
    ∃ f, S.Tracks U hl ha m f := by
  let a := m.emb.comp S.emb
  have r : a.range ≤ U.emb.range := by
    rintro X _ ⟨p,rfl⟩
    exact (k.shows _).mpr (m.stages hl ((h.shows _).mp ⟨p,rfl⟩))
  let j := a.liftThrough U.emb r
  have eq {X} (p : (S.bundle X).Cut) : U.see (j p) = m.emb (S.see p) :=
    a.app_liftThrough U.emb r p
  obtain ⟨e,d,g,he,hd,w⟩ := k.lit
  let l := U.line ∘ m.label hl ha
  have wl (i) : g.unitForm (l i) = (witnessLine d ∘ m.pat ∘ Label.pat) i :=
    w.line (m.label hl ha i)
  obtain ⟨f,cut,line,deg,rank⟩ := h.lift m d U.F j l (fun E p => by
    rw [← eq p, ← w.cut,express, ← g.sendForm_line wl,g.d_sendForm w.cutExact])
  exact ⟨f,fun _ p => by rw [cut,eq],line,deg,rank⟩

end Scene

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
