module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AlignUnary
public import OAI.NumberTheory.Langlands.ED.StrictGauge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.End
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Stock
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mount
import OAI.NumberTheory.Langlands.ED.Pairing

/-!
# A horizontal diagram mounted on a wire
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
@[expose] public section

open ArithmeticIntersections ED Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable (L : T.Level)

/-- Mount data for a diagram, on a wire. -/
structure Plaque {d : Type} [Fintype d] (A : Diagram d L.H.B) where
  tag : B.R.NG
  g : Gauge A (L.wire tag)
  C : CommAlgCat.{0} B.k
  p : Framed B.k d C
  act : C →ₐ[B.k] (hard L tag).End
  horizontal : L.hScalar.Horizontal A
  strict : g.Strict
  reads : g.Reads p (fun c => KEnd.hom (act c))
  strictAct (c) : (L.wire tag).Strict (L.wire tag) (KEnd.hom (act c))

class Mint : Prop where
  wire (A : L.H.Bundle) : ∃ (P X : B.R.NG), 0 < (L.wire P).rank ∧
    ∃ i, (A.tensor (L.wire P)).StrictIso (L.wire X) i
  mount {d : Type} [Fintype d] {A : Diagram d L.H.B} :
    L.hScalar.Horizontal A →
    ∃ (P : B.R.NG), let A' := A.post (tRight (L.wire P).inB)
      0 < (L.wire P).rank ∧ Nonempty (L.Plaque A') ∧
      L.rowDefect A' = L.rowDefect A

variable [L.Stock]

theorem mint (hv : L.hScalar.Valid)
    (hs : L.hScalar.StrictFraming L.scalarHom)
    (hd : ∀ {d : Type} [Fintype d] {A : Diagram d L.H.B},
      L.hScalar.Horizontal A → ∀ {Z : L.H.B}, 0 < brank Z →
        L.rowDefect (A.post (tRight Z)) = L.rowDefect A) :
    L.Mint where
  wire A := by
    obtain ⟨U,hU⟩ := Stock.any_rank (L := L) A.rank (L.H.rank_nonneg _)
    obtain ⟨P,hP,h⟩ := Stock.fit_wire (L := L) A U hU.symm
    exact ⟨P, _, lt_of_lt_of_eq zero_lt_one hP.symm, h⟩
  mount h := by
    obtain ⟨P,X,g,C,p,σ,hP,-,hg,hp,-,ha⟩ := L.exists_mount hv hs h
    have hpos : 0 < brank (L.wire P).inB := lt_of_lt_of_eq zero_lt_one hP.symm
    exact ⟨P, hpos, ⟨⟨X,g,C,p,σ,h.spect hv hpos,hg,hp,ha⟩⟩, hd h hpos⟩

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
