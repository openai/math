module

public import OAI.NumberTheory.Langlands.Panel.Access
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Fan
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lights

/-!
# Interface: coupled campaign

The arithmetic production and the panel experiment meet here.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open ArithmeticGeometry.Langlands

open Panel Real

variable {F K Ω : Type} [Field F] [NumberField F]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  (R : Rows (AbsGal F) K) (k : ℕ) (P : FinPlace F → Prop) (p : Pace) (n : ℕ)

/-- Joint congruence. -/
def Close (g h : AbsGal F) : Prop :=
  R.Congr n g h ∧ (lamp F K k).Congr n g h

/-- Frobenius signal. -/
def Signal (g h : AbsGal F) (v : FinPlace F) : Prop :=
  v.q = v.p.val ∧ ∃ x, Close R k n (h*g⁻¹) (x*v.aFrob*x⁻¹)

def Ping (g h : AbsGal F) : Prop :=
  ∃ v, Signal R k n g h v ∧ p.t ≤ log v.q ∧ log v.q ≤ 3*p.t

def Prize (g h : AbsGal F) : Prop :=
  ∃ v, Signal R k n g h v ∧ p.T ≤ log v.q ∧ log v.q ≤ p.T+2 ∧ P v

/-- One early-low selection. -/
structure Stop (G : Type) {C : Ac.{0}} [Abel C] (X : C) where
  I : Type
  [f : Fintype I]
  L : Layout X I
  tag : I → G

attribute [instance] Stop.f

structure Bridge (Ω : Type) where
  B : Bundle Ω
  rate : B.panel.rate = p.T⁻¹
  size : |len _ B.X - 1| ≤ p.gauge.ε
  c : Campaign B.X
  good : c.Good
  fee : c.fee = 200*p.gauge.ε
  tax : c.tax = (p.J+1 : ℝ)^2
  low : c.Lo → AbsGal F
  high : c.Hi → AbsGal F
  early (g) : ∃ s : Stop (AbsGal F) B.X,
    c.Access s.L (fun i h => Ping R k p n (s.tag i) (high h)) ∧
    ∀ i, Close R k (p.s+1) (s.tag i) g
  negative : ∃ M, c.Option M ∧ ∀ e : c.Edge,
    0 < len _ (M.split.block e).obj →
      Prize R k (fun v => ¬ P v) p n (low e.1) (high e.2)
  positive : ∃ f : R.ι → AbsGal F, ApproxBasis (R.row ∘ f) p.s ∧
    ∀ i, ∃ M, c.Option M ∧ ∀ e : c.Edge,
      0 < len _ (M.split.block e).obj →
        Prize R k P p n (low e.1) (high e.2) ∧
        Close R k (p.s+1) (high e.2) (f i)

/-- Arithmetic-side supply. -/
def Showers : Prop :=
  p.Fair ∧ p.s+1 ≤ n ∧
    ∀ (Ω : Type) [Finite Ω] [Nonempty Ω], Nonempty (Bridge R k P p n Ω)

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
