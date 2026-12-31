module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Credit
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Gap

/-! # Credited gaps -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac

variable [Service] [BookLaw] [SealLaw] [WhAPI] [BureauAPI]
variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {b : x.Buttons} {s : ℕ → ℕ} {m : T.Records}
  {F : Face} {a : ℚ} {c z : Seal.Mode}
  {g : (x.venue U c F m).C.Obj → ℂ} {k : ℝ}
  (hb : t.Backed U F a m b s)
  (hc : c.up) (w : (x.scene U F m).seed.Obj)
  {y : ℚ} (hy : 0 ≤ y)

include hb

omit [SealLaw] [WhAPI] [BureauAPI] in
private theorem credit_charge {d}
    (cr : BP.Credit c (railPath F) (t.gadget U F a m z) d k g) :
    IsCharge (C := (x.venue U c F m).C.triCat) g :=
  let ⟨_,cq,sq,tq,_⟩ := cr
  tq.isCharge (hb.valid c z).license ⟨cq,k,sq⟩

include hc hy

theorem gap_none (cr : BP.Credit c (railPath F) (t.gadget U F a m z) none k g) :
    gap x U b s c F m w ((t.duo F a m).hi y) g = 0 := by
  obtain ⟨_,_,h⟩ := WhAPI.exists_record hb hc z w y hy
  rw [(h.carve hb).gap_eq (credit_charge hb cr),h.none hb cr,sub_self]

theorem gap_some {e : Venue.Writer (Option F)}
    (cr : BP.Credit c (railPath F) (t.gadget U F a m z) (some e) k g) :
    gap x U b s c F m w ((t.duo F a m).hi y) g =
      e (lightBill t U F a m z w y) - e (lightBill t U F a m z w 0) := by
  obtain ⟨_,_,h⟩ := WhAPI.exists_record hb hc z w y hy
  obtain ⟨r,d⟩ := h.some hb cr
  rw [(h.carve hb).gap_eq (credit_charge hb cr),r,d]

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
