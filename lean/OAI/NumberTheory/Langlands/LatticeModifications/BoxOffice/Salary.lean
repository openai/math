module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Price
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.BountyTrusted

/-!
# Creator wages

A maker has a creation operator. Its redemption price is
the WT income of the resulting marked class.
Here we define the salary and explain how an invoice honors it.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
open Wall Lab AG AG.Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)]

/-- Salary specification: select degree, profile and creation
correspondences. -/
structure Creator (S : Shape R) where
  j : ℕ
  i : R.I
  make : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word

variable {S : Shape R} {σ : Type} [Finite σ]
  [Good (pt R.k)] [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]

namespace Creator

variable (f : Creator S)
  (A : Ordnance S) (d : Dial S σ)

/-- Redemption price. -/
abbrev price : Redemption A d := fun μ => μ.cost f.i f.j f.make

variable {A d} {V : Venue (orthant σ)} (b : (A.alcove d).Bounty V)

/-- Salary. -/
abbrev salary : A.D.plaques.weights →ₗ[ℂ] (V.C.Obj → ℂ) :=
  LinearMap.pi (b.price f.i f.j f.make)

end Creator

variable {A : Ordnance S} {d : Dial S σ} {X : A.Rig} {f : Creator S}
  {V : Venue (orthant σ)} {b : (A.alcove d).Bounty V} {T : Tariff}

theorem Paid.salary {w : A.D.plaques.weights} {p : Peak.Invoice ((A.alcove d).q X).dir}
    (h : Paid (f.price A d) w p)
    (pays : b.Pays T) (staff : V.Staffed) (Z) :
    p.read (b.stamp Z X) = f.salary b w Z :=
  h.redeem (pays.trusted Z staff)

theorem Honors.salary {m c n a u t} {g : Slip A d X}
    (h : Honors m c n a u (f.price A d) t g)
    (pays : b.Pays T) (staff : V.Staffed) (Z) :
    b.wage X g.s Z = f.salary b t.weight Z :=
  h.redeem (pays.trusted Z staff)

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
