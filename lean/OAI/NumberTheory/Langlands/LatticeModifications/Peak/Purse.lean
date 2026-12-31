module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Audit
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Votive
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Budget.Margin
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Home
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Relief
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Bond

/-!
# Wallet

Pricing output above the Peak tester. Both unary tellers with
their edict till (pushes computed from the relief edict).

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open DG Supply PIT Wall Lab

variable {r : Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {o : v.Bids}

namespace Pod

variable (x)

structure Funded (D : ℕ) : Prop where
  rich : x.test.Rich D
  bond : x.P.FullBond x.edict x.P.bill

@[instance_reducible]
def till (M : Metal) (f : x.test.Feasible M.C) : Till x.P.dir :=
  Counter.Covenant.cash x.P x.test (fun d => x.edict.relief (x.P.bill d)) M.price f

@[instance_reducible]
def branch (p : Invoice x.P.dir) : x.Branch where
  route := x.P.dir.old
  pay M f X := p.read (fun s => (x.till M f).register.pay s X)

end Pod

structure Arena.Funded (v : Arena S B) (o : v.Bids) (D : ℕ) : Prop where
  rich : (v.test o).Rich D
  bond : v.m.Q.FullBond (v.edict o) (v.m.bill v.U)

namespace Duo

/-- Explicit purse for a pair of unary invoices.
Degree D is for this peak (can choose a larger one e.g.
to bound d), μ as in Ceremony (pay aperture),
vol is a user-specified positive normalization (for Tiny). -/
def purse (t : Duo x y v) (D d : ℕ) (μ : ℝ)
    (b : Budget) (δ vol : ℝ) (p : Invoice x.P.dir) (q : Invoice y.P.dir) :
    Award x y :=
  ⟨x.branch p, y.branch q, Climb.key D d t.C μ, b.margin D * δ, vol⟩

end Duo

class WalletLaw : Prop where
  audit {R : Roster} {I : Type} {S : Wall.Shape R} {B : Machine I}
    {x : Pod S B} {D : ℕ} {p : Invoice x.P.dir} :
    x.Funded D → p.Eligible → (x.branch p).Audit D
  purse {R : Roster} {I : Type} {S : Wall.Shape R} {B : Machine I}
    {x y : Pod S B} {v : Arena S B} {o : v.Bids} {t : Duo x y v}
    {u z D d : ℕ} {μ : ℝ} {b : Budget} {δ vol : ℝ}
    {p : Invoice x.P.dir} {q : Invoice y.P.dir}
    [Probe.PricingAPI] (h : t.Links o) :
    t.Fits → x.Funded u → y.Funded z → v.Funded o D →
    0 < d → d ≤ D → 0 < vol →
    Ceremony t.saddle x.H y.H d t.C μ b δ p q →
    (t.purse D d μ b δ vol p q).Ready t ∧ Guaranteed h (t.purse D d μ b δ vol p q)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
