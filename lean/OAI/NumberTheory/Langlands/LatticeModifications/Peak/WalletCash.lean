module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.WalletProof
public import OAI.NumberTheory.Langlands.LatticeModifications.CashLaw

/-!
# Wallet + cash assembly
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open DG Supply PIT Wall Lab _root_.CategoryTheory Test

variable {r : Wall.Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {o : v.Bids}

variable [CashLaw]

theorem Pod.Funded.lit {d : ℕ} (u : x.Funded d) : x.Lit d :=
  ⟨u, fun c f => CashLaw.valid f (u.bond.covenant u.rich) c⟩

theorem Arena.Funded.lit {d : ℕ} (u : v.Funded o d) : v.Lit o d := by
  have h := u.bond.covenant u.rich
  refine ⟨u, fun c f => ⟨(CashLaw.valid f h c).register, CashLaw.counts f h c⟩⟩

theorem wallet_assembled [BookLaw] [Price.InitialAPI] [BUP.Law]
    [CoeffLaw] [TariffLaw] [CarryLaw] [OperatorLaw] [Probe.PricingAPI] [RFLaw] [AuditLaw] [Facade.Law] :
    WalletLaw where
  audit x := x.lit.audit
  purse _ _ x y v := Duo.purse_works x.lit y.lit v.lit

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
