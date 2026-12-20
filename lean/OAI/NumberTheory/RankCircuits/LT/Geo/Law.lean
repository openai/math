module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Matches
public import OAI.NumberTheory.RankCircuits.LT.Kernel.GroundFloor
public import OAI.NumberTheory.RankCircuits.LT.Amp.GL
public import OAI.NumberTheory.RankCircuits.LT.Amp.Smooth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

/-- Exclude every ratio from E itself. -/
def Escapes (p : Ade E × Ade E) : Prop :=
  ∀ x : E, x ≠ 0 → p.1 ^ 2 ≠ Ade.diag (x + x⁻¹ + 2) * p.2

/-- Geometric comparison law (under escape of nonelliptic terms). -/
class Law : Prop where
  comparison {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {t : Flight F E}
    {A : Amp (GL2 (Ade E))} {B : Amp (GL2 (Ade F))}
    {f : GL2 (Ade E) → ℂ} {g : GL2 (Ade F) → ℂ} {s : ℝ}
    (hs : 0 < s)
    (matchup : t.Matches A B)
    (hf : A.Has f) (hg : B.Has g)
    (levUp : Ade.rightLevel E A) (levDown : Ade.rightLevel F B)
    (escUp : ∀ x, f x ≠ 0 → Escapes (t.castUp x))
    (escDown : ∀ x, g x ≠ 0 → Escapes (t.castDown x)) :
    Kernel.tr (t.d * s) id g = t.d * Kernel.tr s (GL2.map (Ade.map t.job)) f

end OAI.NumberTheory.RankCircuits.LT.Geo
