module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets

/-!
# Chart interface

Incidence packet for independent translates. `l` approximates log Λ.
Near error tolerance `exp (-q)` can beat any prescribed power of T.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real Filter

@[expose] public section

open Incidence.Packets

variable {K K₀ : GField} {C : Ac.{0}} [Abel C] [Measured C] {X : C}

/-- Sharp far error. -/
def farError (T q l : ℝ) : ℝ := exp (-T/2 + l + 20*q)

def spanHalf (k : ℕ) (μ : ℝ) : ℝ := μ + k + 4

/-- Link on labels. -/
def Frob (bad : Set (FinPlace ℚ)) (x y : K.G) (p : FinPlace ℚ) : Prop :=
  p ∉ bad ∧ ∃ g : AbsGal ℚ, K.proj (g * p.aFrob * g⁻¹) * x = y

/-- Near square, coarsening low vertices by label only.
For blocks of positive length we need existence of a small prime. -/
structure Hem (bad : Set (FinPlace ℚ)) (q : ℝ) (a b : Row K X) where
  lay : Layout X (K.G × b.I)
  defect : lay.defect (len C) ≤ exp (-q)
  left : lay.Refines (len C) (a.lay.map a.label) Prod.fst (exp (-q))
  right : lay.Refines (len C) b.lay Prod.snd (exp (-q))
  link (e) : 0 < rk (lay.split.block e) →
    ∃ p, Frob bad e.1 (b.label e.2) p ∧ log p.q ≤ 200*q

abbrev Idx {k : ℕ} (low : Fin k → Row K X) := Σ i, (low i).I

structure Chart (le : K₀ ≤ K) (bad : Set (FinPlace ℚ)) (k : ℕ) (μ T q l : ℝ) (X : C) where
  low : Fin k → Row K X
  high : K₀.G → Row K X
  far : Pins K
  slope_low (i v) : |(low i).slope v + i.val| ≤ exp (-4*q)
  slope_far (j) : |far.slope j + T| ≤ spanHalf k μ
  label_high (g i) : GField.res le ((high g).label i) = g
  defect_low (i) : (low i).lay.defect (len C) ≤ farError T q l
  defect_high (g) : (high g).lay.defect (len C) ≤ exp (-q)
  pair (i g) : Hem bad q (low i) (high g)
  obs : Idx low → Sb X
  prob : Idx low → far.I → ℝ
  represents (i) : (low i).lay.Represents (fun v => obs ⟨i, v⟩)
  graph : RankMotion.Graph (farError T q l) k obs prob
  prime : Idx low → far.I → FinPlace ℚ
  link (i j) : prob i j ≠ 0 →
    Frob bad ((low i.1).label i.2) (far.label j) (prime i j) ∧
    |far.slope j + log (prime i j).q - (low i.1).slope i.2| ≤ exp (-T^2 - exp l)
  factor : Idx low → ℝ
  coeff (i) : |factor i - (2 * spanHalf k μ)⁻¹| ≤ farError T q l
  mass (i p) : |log p.q - T| ≤ μ →
    ∑ j, ({p} : Set _).indicator (fun _ => prob i j) (prime i j) = factor i * weight p

def ChartTheorem : Prop :=
  ∀ (K₀ : GField) (bad : Set (FinPlace ℚ)) (k : ℕ) (μ : ℝ),
    bad.Finite → 0 < k → 1 ≤ μ →
    ∃ c : ℝ, 2 ≤ c ∧
    ∀ T q l : ℝ, c ≤ T → c * log T ≤ q → c*q ≤ T →
    0 ≤ l → l ≤ T/2 - 100*q →
    ∀ (K : GField) (le : K₀ ≤ K), Allowed bad 2 T K →
    ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
      ∃ p : Panel.Normal Ω rate, Nonempty (Chart le bad k μ T q l p.X)

end
end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
