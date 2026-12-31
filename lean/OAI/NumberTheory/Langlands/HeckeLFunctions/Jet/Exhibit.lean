module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.FilmFilm
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.GlassCost

/-!
# Criterion via jet ports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED ArithmeticIntersections Arith Scope
variable [Division]
  {C : Ac.{0}} [Tensor C] {U S : Scope C}
  {k : Type} [Field k] [Algebra K0 k] {k₀ : Scalars C k}
  {R R₁ R₂ : Arith} {P : U.Paint R} {P₁ : S.Paint R₁} {P₂ : S.Paint R₂}
  {d : ℕ} {X Y : C}

/-- Shapes assigned to devices at site-axis. -/
abbrev Shutter (P₁ : S.Paint R₁) (H : C) :=
  ∀ {d} {X}, Device P₁ X (Spread d) → Shape S H X (Spread d)

variable {H K : C}

structure Exhibits (k₀ : Scalars C k)
    (F : AF R.B C) (x : Port P P₁) (m : ℝ)
    (L : S.sys.Loader S.sys H) (M : S.sys.Loader S.sys K)
    (w : Shutter P₁ H) : Prop where
  mass : S.sys.mass H = m
  guides {B : Type} [CommRing B] [Algebra k B] {d X}
    (c : Device P₁ X (Spread d)) (r : Key k₀ B S X) :
    c.Wired → r.Live P₁ → Guides L c r (w c)
  strip {B : Type} [CommRing B] [Algebra k B]
    {d X} {q : Key k₀ B U X} {p : Framed k (Stamp d) B}
    (a : Device P X (Stamp d)) (D : Set (Width (Stamp d))) :
    a.Mounts q p → a.Wired →
    ∃ v : StillEval L M (q.shift x.j) p (a.A.post F) D,
      (∀ n, v.loss n = flare a.A m n) ∧
      (∀ {Y} (c : Device P₁ (X ⊗ₒ Y) (Spread d)),
        c.Wired → (a.move x.m).LeftSplit c → v.West (w c)) ∧
      ∀ {Y} (c : Device P₁ (Y ⊗ₒ X) (Spread d)),
        c.Wired → (a.move x.m).RightSplit c → v.East (w c)

def PresentsPair (k₀ : Scalars C k)
    (F : AF R.B C) (x : Port P P₁) (y : Port P P₂) : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ (H K : C) (L : S.sys.Loader S.sys H) (M : S.sys.Loader S.sys K)
      (w : Shutter P₁ H) (e : Shutter P₂ K),
        L.Commute M ∧ Exhibits k₀ F x m L M w ∧ Exhibits k₀ F y m M L e

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
