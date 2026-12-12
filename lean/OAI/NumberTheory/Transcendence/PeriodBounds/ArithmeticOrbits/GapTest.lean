module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Certificates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Comparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Binary

/-!
# Gap test

Internal lemma interface for *Arithmetic estimates* §6.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open Filter Matrix SchwarzBounds FlagInterpolation LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

attribute [local instance] binary

variable {I : Type} [DecidableEq I] [Fintype I]

def onField (G : Subgroup (GL I ℤ_[2])) : Subgroup (GL I ℚ_[2]) :=
  G.map (GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]))

/-- Prescribe some invariant of transport. -/
structure Ink (G : Subgroup (GL I ℤ_[2])) where
  α : Type
  color : G → α
  finite : (Set.range color).Finite
  locallyConstant : IsLocallyConstant color
  shift : ∀ a b c, color a = color b → color (c * a) = color (c * b)

def Ink.count {G : Subgroup (GL I ℤ_[2])} (x : Ink G) : ℕ :=
  (Set.range x.color).ncard

def Ink.has {G : Subgroup (GL I ℤ_[2])} (x : Ink G) (want : G) (g : GL I ℤ_[2]) : Prop :=
  ∃ h : g ∈ G, x.color ⟨g,h⟩ = x.color want

section
variable [Arena.Facts]

structure Draw {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    (G : ℕ → Subgroup (GL I ℤ_[2])) (x : ∀ n, Ink (G n)) (want : ∀ n, G n)
    (t : Tint S k N) (s : Score S I) : Prop where
  wt : InScale N s.wt
  fits : Fits N s.F
  pure : s.G = s.F
  effective : s.F 0 = ⊤
  ink : ∀ᶠ n in S.U, (x n).has (want n) (s.g n)
  profile : Standard (t.L.state s.diag)

structure Paints (G : ℕ → Subgroup (GL I ℤ_[2])) (floor : ℕ → ℝ) (N : ℕ) : Prop where
  draw (S : Scale ℕ) (k : LogScale S.U) (scale : ArithmeticScale S k)
    (two : ∀ n, 2 ≤ k.height n) (high : ∀ᶠ n in S.U, floor n ≤ k.height n)
    (x : ∀ n, Ink (G n)) (target : ∀ n, G n)
    (few : ∀ᶠ n in S.U, ((x n).count : ℝ) ^ 4 ≤ k.height n)
    {D : Type} [Finite D]
    (q : D → Table S (fun _ : Unit => I) → ℝ) (hq : ∀ d, Measurement (q d)) :
    ∃ (t t' : Tint S k N) (s s' : Score S I),
      Draw G x (fun _ => 1) t s ∧ Draw G x target t' s' ∧
      ∀ d, q d (t.table (fun _ => s)) = q d (t'.table (fun _ => s'))

end

/-- The availability of common answers while prescribing low-orbit
transports yields a matrix certificate. 'floor' is an allowed
lower bound on the measurement scale. -/
structure DyadicGapBound : Prop where
  comb [Arena.Facts] {I : Type} [DecidableEq I] [Fintype I]
    (G : ℕ → Subgroup (GL I ℤ_[2])) (k : ℕ → ℝ) (hk : Tendsto k atTop atTop)
    (floor : ℕ → ℝ) (grow : Tendsto floor atTop atTop) (quiet : Quiet atTop k floor)
    (paint : ∀ᶠ N in atTop, Paints G floor N) :
    Comb atTop k (fun n => table (onField (G n)))

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
