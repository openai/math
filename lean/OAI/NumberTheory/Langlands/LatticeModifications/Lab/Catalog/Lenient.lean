module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.BUP.Lenient
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.DG.Exact

/-! # Leniency of catalogs -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog
open DG Filter CategoryTheory Limits
open scoped ZeroObject

variable {I ι : Type} {U : UFrame I} {L : Lab ι} {B : Catalog U L}
  {P : Press B.C}

namespace Accepts

variable (a : B.Accepts P) (v : (B.K P).Valid)
include a v

theorem thin : (B.K P).Thin := by
  let := v.pre_stable
  let Y : (B.K P).pre.Obj := 0
  have y : (B.K P).Neg Y.1 :=
    v.verdier.isZero_iff.mp ((B.K P).q.exact.isZero (isZero_zero _))
  intro X x
  exact (a.neg _ X.2).mpr (((a.neg _ Y.2).mp y).congr' (by
    filter_upwards [x] with i xi
    have yi : IsZero (Y.1 i) := ((B.K P).eval i).exact.isZero (isZero_zero _)
    rw [B.bid_iso _ (yi.iso xi)]))

theorem lenient : (B.K P).Lenient where
  valid := v
  thin := a.thin v
  bulk_iso e x := by
    obtain ⟨⟨p,q,f⟩,k,g⟩ := (a.bulk _).mp x
    refine (a.bulk _).mpr ⟨⟨p,q,?_⟩,k,?_⟩
    · filter_upwards [e,f] with i ei xi
      exact ⟨(B.basePrice i).high_iso xi.1 ei.some, (B.basePrice i).low_iso xi.2 ei.some⟩
    · filter_upwards [e,g] with i ei gi
      rwa [← B.bid_iso _ ei.some]

end Accepts

theorem lenient (v : B.bup.Valid) : B.bup.Lenient :=
  B.accepts.lenient v

theorem InPrint.lenient [BookLaw] {d} (a : B.InPrint d P) :
    (B.K P).Lenient :=
  a.accepts.lenient a.valid

theorem Stock.lenient [BookLaw] {d} (a : B.Stock d) : B.bup.Lenient :=
  a.inPrint.lenient

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog
