module

public import OAI.NumberTheory.Langlands.RS.Integral
public import OAI.NumberTheory.Langlands.RS.Factored
public import OAI.NumberTheory.Langlands.UnipQ
public import OAI.NumberTheory.Langlands.MGL.Split
public import OAI.NumberTheory.Langlands.MGL.UnipQ
public import OAI.NumberTheory.Langlands.AddCharacter.Whittaker
public import OAI.NumberTheory.Langlands.PureSB

/-! Interface: integral factorization on the unipotent quotient. -/

@[expose] public section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.RS

open MGL

/-- Factorization on factored Whittaker functions. -/
class IntegralFactorization (F : Type) [Field F] [NumberField F] : Prop where
  eq {m : ℕ} (b : Balanced)
    {W : MGL (b.rank m) (Adele F) → ℂ} {W' : MGL m (Adele F) → ℂ}
    {w : ∀ v : Place F, MGL (b.rank m) v.Comp → ℂ}
    {w' : ∀ v : Place F, MGL m v.Comp → ℂ} {c c' : ℂ}
    (hw : Factored W w c) (hw' : Factored W' w' c')
    {ψ : ∀ v : Place F, AddCharacter v.Comp}
    (hwv : ∀ v, (ψ v).IsWhittaker (w v)) (hw'v : ∀ v, (ψ v)⁻¹.IsWhittaker (w' v))
    {Φ : ∀ v : Place F, (Fin m → v.Comp) → ℂ} (hΦ : IsPureSB Φ)
    {s : ℂ} (hi : Integrable (bFn b W W' (Adele.tensor Φ) s) (unipAdelQ m F))
    {z : ℂ} (hz : HasProd (fun v => bIntegral b (unipLocalQ m _) (w v) (w' v) (Φ v) s) z) :
    bIntegral b (unipAdelQ m F) W W' (Adele.tensor Φ) s = c * c' * z

end OAI.NumberTheory.Langlands.RS
