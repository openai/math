module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Fit.Outfit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Lines.LinesNear
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Tracks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Alignment
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongIso

/-!
# Cut exactness and strength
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

variable (h : S.Fit) (k : U.Fit)

include h
variable [B.Valid] [T.Valid] [ActiveAPI]

theorem Fit.cutExact {e : T.Active y} [e.Valid]
    (f : BasedMap S.F e.F) (hm : m.factor = 1)
    (cut : ∀ {X} (p : (S.bundle X).Cut), f.cut p = e.cut (m.emb (S.see p))) :
    f.CutExact :=
  f.cutExact_of_near h.generates h.lines.near (fun _ p => by
    rw [cut,e.d_cut,m.d_emb,hm,EReal.coe_one,one_mul,h.degree p])

variable [Spectrum T]
include k

theorem Fit.firm {hl : L ≤ M} {ha : a ≤ b} (hm : m.factor = 1)
    (f : BasedMap S.F U.F) (hf : S.Tracks U hl ha m f.toBasedTMap) :
    f.CutExact ∧ f.Strong := by
  constructor
  · exact f.cutExact_of_near h.generates h.lines.near (fun _ p => by
      rw [k.degree _,hf.cut _,m.d_emb,hm,EReal.coe_one,one_mul,h.degree p])
  · obtain ⟨e,d,g,he,hd,w⟩ := k.lit
    have := h.coherent
    have : e.R.Coherent := e.regular.coherent
    have cut {X} (p : (S.bundle X).Cut) :
        (f.seq g).cut p = e.cut (m.emb (S.see p)) := by simp [w.cut,hf.cut _]
    refine (Map.strong_seq_iff _ _ w.strong).mp (aligned m h.shows h.generates d
      (f.seq g) (h.cutExact m (f.seq g) hm cut) cut ?_)
    intro i
    change (f.toTMap.seq g.toTMap).unitForm _ = _
    rw [unit_seq,hf.line]
    exact w.line _

end Scene

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
