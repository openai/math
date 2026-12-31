module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Comparison
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Law.HBLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Local.HBLocal
public import OAI.NumberTheory.Langlands.Valid

/-! Stamps split the horizontal register. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric
open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp

variable {B : Base} {G : Type} [Finite G] [B.R.Coherent]

structure Spin.Printed (s : Spin) (H : HB B.R s.A) (S : SectorRay B G)
    (c : Fin s.d → ℝ) : Prop where
  alive_shelf : Alive (s.shelf H S c)
  stamp_rational a : (s.shelf H S c).Rational (s.stamp H a)
  stamp_rank a : rk (s.stamp H a) = (s.shelf H S c).rank / Nat.card s.posn
  stamp_sup : ⨆ a, s.stamp H a = ⊤
  sp_stamp_sup [Fintype s.posn] (p : Nat.Primes) (pr : p ≠ S.r) (ne : p.val ≠ 2) (t : ℝ) :
    Finset.univ.sup (fun a => sp (B.prime p) t (s.shelf H S c) (s.stamp H a)) = ⊤

class StampAPI : Prop where
  printed {B : Base} [B.Valid] {G : Type} [Finite G] [B.R.Coherent]
    {s : Spin} {H : HB B.R s.A} {S : SectorRay B G} :
    0 < (s.A : ℝ) → H.Law → HB.Local B H → S.Good →
    ∀ c, s.Printed H S c

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
