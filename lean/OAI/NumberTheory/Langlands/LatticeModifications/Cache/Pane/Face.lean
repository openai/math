module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Goods

/-! Positive geometry and claims recorded at a station. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Filter Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type}
    (t : Trolley h M)

/-- Year scanner, at a chosen filter on packets. -/
abbrev aerial (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)
    (D : Gleaner x U m) (l : Filter (test x U F m).Packet) :
    Scanner (venue x U F m).C :=
  ⟨D.metal, _, see x U F m D, l⟩

structure Lit (D : Gleaner x U m) : Prop where
  mint : D.Good 1
  drawX : Nonempty (Draw h.ex U F m D)
  drawY : Nonempty (Draw h.ey U G m D)
  left : ∃ l, (aerial h.ex U F m D l).Good ∧ ∀ v, ∀ᶠ p in l, t.HotX v p
  right : ∃ l, (aerial h.ey U G m D l).Good ∧ ∀ᶠ q in l, t.HotY q

variable [GeneralizedBooleanAlgebra M]

abbrev jointClaim (a : Gilt t) (q : Tint t) :=
  due x U m t.recipe t.Ω (t.label a.s a.x q.1) (t.joint a.s a.x q.1)

/-- Geometry, test detection and joint revenue. -/
structure Clear : Prop where
  complete : LengthComplete (coeff x U m).C
  sill : (sill t).Valid
  hinge : Shuttle.Hinged h.hedgeX (x.viewer m)
  light (D : Gleaner x U m) : D.Good 1 → Lit t D
  existsLight : ∃ D, Lit t D
  assembly : ∀ a q, (jointClaim t a q).Assembled t.Ω

def RawSync (z : h.Hull M) (D : Gleaner x U m) (q : h.tY.Packet) : Prop :=
  Nonempty ((z.T q).post (h.glanceX D).rep ≅
    z.S.post (((h.glanceY D ≫ (h.tY.atPacket _ q).arr).rep).post _))

/-- Positive claims, before safety. -/
structure Day : Prop extends Clear t where
  voucher : Nonempty (t.Voucher t.hull)
  sync (D : Gleaner x U m) : D.Good 1 → ∀ q, t.HotY q → RawSync t.hull D q

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
