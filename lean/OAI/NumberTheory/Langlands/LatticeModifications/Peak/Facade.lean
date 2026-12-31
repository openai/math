module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Invoice.InvoicePoly
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Budget.Margin

/-!
# The peak facade

A column (one item of coefficient price data at both unary slots
and the peak) can pay all aperture questions. Slots and peak assume
their own price/register conclusions as inputs. The law is
the implication from column inputs and geometry to settlement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open DG Lab Supply PIT _root_.CategoryTheory _root_.Filter Topology
open MvPolynomial

namespace Facade

variable {r : Wall.Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {o : v.Bids}
  {M : Metal}

/-- Peak prices at this coefficient, with enough data to pay scripts. -/
structure Stall (v : Arena S B) (o : v.Bids) (M : Metal) where
  P : v.m.Q.dir.cone.Chart ((v.test o).Rep M.C).triCat
  sp : v.m.Q.desk.E → ((v.test o).Rep M.C).Obj → Prop

@[instance_reducible] def Stall.reg (W : Stall v o M) : Register v.m.Q.dir :=
  ⟨⟨(v.test o).Rep M.C, W.P⟩, W.sp⟩

structure Stall.Good (W : Stall v o M) (D : ℕ) : Prop where
  valid : W.reg.Valid D (tariff D)
  counts : W.reg.Counts D

/-- Slot label. -/
def offset (v : Arena S B) (y : Pod S B) (sat a b : ℚ) :=
  rc (qr (v.target y sat a b))

/-- Active slot's horizontal reference vector (inside peak). -/
def hor (v : Arena S B) (x : Pod S B) :=
  rc (v.m.Q.hor (v.m.inlet x.F (qr x.H)))

/-- Compatibility of one raw slot at primary prices. Includes a
witness through *some* interior unary tester position (`middle`),
for transferring phase-band bounds. -/
structure Slot (W : Stall v o M)
    (y : Pod S B) (l : x.Branch) (p : Invoice x.P.dir)
    (g : x.P.desk.Hom v.m.Q.desk)
    (sat a b : ℚ) (F : Enh x.test.T (v.test o).T)
    (m : x.test.Feasible M.C) : Prop where
  middle : ∃ u ∈ x.test.cone.tube, ∃ t ∈ v.m.Q.dir.cone.ctube,
    ∀ X, (x.test.venue M.price m).P.fare u ((F.pre M.C).obj X) = W.P.fare t X
  fare (z : ℂ) : 0 < z.im → ∀ X,
    (x.test.venue M.price m).P.fare (l.route (z • rc (qr x.H))) ((F.pre M.C).obj X) =
      W.P.fare (z • hor v x - offset v y sat a b) X
  pay (X) :
    l.pay M m ((F.pre M.C).obj X) =
      eval (offset v y sat a b) (p.posted g W.reg X)

/-- One face of the facade: every asked slot is compatible. -/
structure Face (W : Stall v o M) {i : v.Ramp x}
    (h : v.Linked i o) (sat : ℚ)
    (y : Pod S B) (l : x.Branch) (p : Invoice x.P.dir)
    (g : x.P.desk.Hom v.m.Q.desk) : Prop where
  eligible : p.Eligible
  safe : l.route.Safe (orthant x.F) x.test.cone
  bench (m) : ∃ D, (x.test.venue M.price m).P.Bench D
  through (m) : (x.test.venue M.price m).Through
    (l.route (orthant x.F).base) (l.pay M m)
  capped (m) : ∃ k, (l.primary x.H M m Complex.I).Capped (l.bill M m) k
  slot : ∀ m a b w F, Asked h (v.target y sat) a b w F →
    Slot W y l p g sat a b F m

/-- Tiny numerical criterion *after* evaluating flares in the
raw peak. -/
def Wick (W : Stall v o M) (q : Award x y) (sat : ℚ)
    {C : DGCat.{0}} (f : Hear C)
    (Γ : Enh C ((v.test o).Rep M.C)) :=
  ∃ L : ℚ, ∀ z : ℂ, 0 < z.im → ∀ X,
    Tendsto
      (fun a : ℚ => (q.amount * (a:ℝ)^q.K.d)⁻¹ •
        W.P.fare (z • hor v x - rc (qr (v.tick x y sat L a 0))) (Γ.ob X))
      (𝓝[>] (0:ℚ)) (𝓝 (f z X))

/-- Both faces. -/
structure Both {t : Duo x y v} (h : t.Links o) (sat : ℚ)
    (W : Stall v o M) (q : Award x y)
    (D d : ℕ) (μ : ℝ) (budget : Budget) (δ : ℝ)
    (p : Invoice x.P.dir) (r : Invoice y.P.dir) : Prop where
  complete : M.price.Complete
  good : W.Good D
  ask : Duo.Askable h sat
  ready : q.Ready t
  key : q.K = Climb.key D d t.C μ
  margin : q.η = budget.margin D * δ
  ceremony : Ceremony t.saddle x.H y.H d t.C μ budget δ p r
  left : Face W h.left sat y q.left p
    (ceremony.good.left.good.deskHom ceremony.good.mount.healthy)
  right : Face W h.right sat x q.right r
    (ceremony.good.right.good.deskHom ceremony.good.mount.healthy)

/-- The facade price theorem. -/
class Law : Prop where
  settles {R : Wall.Roster} {I : Type} {S : Wall.Shape R} {B : Machine I}
    {x y : Pod S B} {v : Arena S B} {o} {t : Duo x y v} {M : Metal}
    {h : t.Links o} {sat W q D d μ budget δ p r}
    (b : Both h sat W q D d μ budget δ p r)
    {C : DGCat.{0}} [Stable C]
    {Γ : Enh C ((v.test o).Rep M.C)} {f Z inp} :
    Wick W q sat f Γ → Realizes f Z inp →
      Settles h q sat M inp (Γ.comp Z)

end Facade
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
