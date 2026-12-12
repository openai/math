module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LWDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ResidualRational
public import OAI.NumberTheory.Transcendence.ACF.Defs

/-!
# LW: interface for Residual

* Every irreducible set of dimension d in characteristic zero satisfies
  some `Cert d h`.
* Such a certificate implies the sharp Lang–Weil upper bound provided `h < p`.
* Certificates are monotone (`Cert.mono`) and effectively first-order.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.J.LW

open ACF Effective

class Toolkit : Prop where
  char_zero {ι : Type} [Fintype ι] {Y : Set (ι → ℂ)} {d : ℕ}
    (hirr : Groups.ZIrreducible Y) (hd : Groups.zdim Y = d) :
    ∃ h, Cert d h Y
  bound {ι K : Type} [Fintype ι] [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {Y : Set (ι → K)} {d h : ℕ} (c : Cert d h Y) (hp : h < p) :
    Residual.Bound p d Y
  sd_cert : Can (
    ALL (ι : Type) [Fintype ι] [ERep ι] (w : World) (Γ : Scene w) (Y : Set (ι → w.K)),
      finData ι ⟶ₑ arity Γ ⟶ₑ
      INPUT d h,
        (ALL (δ : Scene w) (x : ι → w.K), arity (Γ.push δ) ⟶ₑ sd (Γ.push δ) x ⟶ₑ sd (Γ.push δ) (x ∈ Y))
          ⟶ₑ sd Γ (Cert d h Y))

end OAI.NumberTheory.Transcendence.MumfordTate.J.LW
