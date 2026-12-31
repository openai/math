module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK.Top
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Shear

/-!
# A casing after ambient realization
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
open ED
variable [Division]
variable {d : Type} [Fintype d]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
variable {c : L.Casing l d} {w : ℝ} {f g : Profile q.G} {W : Width d}
variable (h : c.OK)
include h

variable [ResolutionAPI false] [BasedUniqueAPI]

public lemma wet {e : Type} [Fintype e] (D) (A : Diagram e (lie q).H.B) :
    (L.realDiagram (A.post c.map.bundleAF)).IsoOn ((lie q).realDiagram A) D :=
  (h.map.iso_realize ((lie q).D.sub.horiz_valid false (by simp))
    (L.D.sub.horiz_valid false (by simp)) A).symm.mono (Set.subset_univ _)

public lemma wetTape :
    (L.realDiagram (c.tape w)).IsoOn (c.F.T w) (c.F.domain w) :=
  (((wireCmp c w).isoOn fun _ _ => IsoA.inv_isIso _).post _).trans
    ((h.wet _ _).trans ((h.lift.tape_natural w).isoOn fun _ => h.lift.tape_iso))

public lemma wetSlot (hf : l.SlotOK 0 f) :
    (L.realDiagram (c.slot w f)).IsoOn (c.F.slot w f) Set.univ :=
  let k := h.lift.slot w hf
  (h.wet _ _).trans (k.cmp_natural.isoOn fun W _ => k.cmp_iso W)

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI] [T.Marshal]

public lemma wetTurn (hf : l.Badge f) (z : L.Z) :
    (L.realDiagram ((c.slot w f).post (L.D.translate false z).bundleAF)).IsoOn
      (c.F.slot w (h.turn f z)) Set.univ := by
  let k := h.lift.slot w hf.ok
  let y := TimeGroup.map (projOfLE h.le) z
  have d := (k.translate_natural y).isoOn (fun _ _ => k.translate_iso y _)
  have i := (iso_widen_translate h.le h.map (c.input w f) z).trans (d.post c.map.bundleAF)
  exact (i.post _).trans (h.wetSlot (h.badge_turn hf z).ok)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK
