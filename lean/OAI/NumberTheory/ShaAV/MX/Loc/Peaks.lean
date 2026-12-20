module
public import OAI.NumberTheory.ShaAV.MX.Loc.Hermitian
public import OAI.NumberTheory.ShaAV.MX.Loc.Padding
public import OAI.NumberTheory.ShaAV.PV.Forms
public import OAI.NumberTheory.ShaAV.Inf.Arc
public import OAI.NumberTheory.ShaAV.Analytic.Defs

/-!
## Peak sums and the cutoff estimate

On a finite set of sites with torus addresses, we use a denominator
form obtained by summing high powers of linear forms, one peaking at
each site. Partial sums give numerators in the same degree. Ratios
serve as a rational partition of unity. Here we define the sums and
isolate the analytic estimate required for these ratios: exponentially
accurate cutoffs at buffered sites, including control after taking jets.
-/

@[expose] public section
noncomputable section
namespace SAV.MX.Loc

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Finset Real MvPowerSeries

lemma peak_mem (X : PV) (e : ℂ ≃+* ℂ) (x : X) : peak X e x ∈ X.forms 1 :=
  (X.forms 1).sum_mem fun i _ => (X.forms 1).smul_mem _ (X.var_mem i)

/-- Configuration of sites and their addresses at a particular complex place.
`L` is large compared to geometric constants as well as a log-resolution cost. -/
structure ArrayData (X : PV) (S : Type) [Fintype S] (n : ℕ) where
  e : ℂ ≃+* ℂ
  L : ℝ
  pt : S → X
  pos : S → Fin n → UnitAddCircle
  large : 100 ≤ L
  ambient : (Fintype.card X.ι : ℝ) ≤ L
  many : (Fintype.card S : ℝ) ≤ exp (L^3)
  sep : ∀ x y, x ≠ y → exp (-L^2) ≤ dist (pos x) (pos y)
  metric : ∀ x y,
    4 * dist (pos x) (pos y) ^ 2 / L ≤
      X.chord (.inf e) (pt x) (pt y) ^ 2 / (8 * (Fintype.card X.ι + 1))

namespace ArrayData

variable {X : PV} {S : Type} [Fintype S] {n : ℕ} (G : ArrayData X S n)

attribute [money_add L] large

abbrev w := World.inf G.e

/-- Sum over a subset of the peaks. -/
def burst (N : ℕ) (s : Finset S) : X → ℂ :=
  ∑ x ∈ s, peak X G.e (G.pt x) ^ N

lemma burst_mem (N : ℕ) (s : Finset S) : G.burst N s ∈ X.forms N := by
  apply Submodule.sum_mem
  intro x _
  simpa using X.pow_mem (peak_mem X G.e (G.pt x)) N

variable {σ : Type}

/-- Arc through a site, with coordinate control on a tiny polydisc. -/
structure Fits (x : S) (t : X.Arc σ) : Prop where
  base : t.base = G.pt x
  bound (i : X.ι) (hi : X.Peak G.w (G.pt x) i) (j : X.ι) :
    G.w.Gauss (fun _ => exp (-G.L^4)) (t.aff i j) 2

/-- The utility of the peak sums at high powers. -/
structure Cutoff : Prop where
  unit {σ : Type} [Finite σ] {x : S} {t : X.Arc σ}
    (ht : G.Fits x t) (N : ℕ) (hN : exp (G.L^4) ≤ N) :
    IsUnit (t.form N (G.burst N univ))
  approx {σ : Type} [Finite σ] {x : S} {t : X.Arc σ}
    (ht : G.Fits x t) (N : ℕ) (hN : exp (G.L^4) ≤ N)
    {τ b : ℝ} (hτ : G.L^5 ≤ τ) (hb : 0 ≤ b) (hmesh : τ * G.L^10 ≤ N * b^2)
    (s : Finset S) (hs : ∀ y, dist (G.pos x) (G.pos y) ≤ b → (x ∈ s ↔ y ∈ s))
    (a : σ →₀ ℕ) (ha : (a.degree : ℝ) ≤ τ) [DecidableEq S] :
    G.w.v (coeff a ((if x ∈ s then 1 else 0) -
      t.form N (G.burst N s) * (t.form N (G.burst N univ))⁻¹)) ≤ exp (-4*τ)

end ArrayData
end SAV.MX.Loc
