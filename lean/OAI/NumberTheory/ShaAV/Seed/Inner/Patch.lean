module

public import OAI.NumberTheory.ShaAV.Mark.Jet
public import OAI.NumberTheory.ShaAV.Seed.Inner.Factor
public import OAI.NumberTheory.ShaAV.Disc.Defs
public import OAI.NumberTheory.ShaAV.AG.CI.Basic
public import OAI.NumberTheory.ShaAV.Seed.Sec

/-!
# Stable inner patch: interface

Given the jet conditions at a mark and an accurate approximation,
controls *all* zeros in the mark's residue disc, with matching
count, simplicity and separation.
-/

@[expose] public section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC MvPowerSeries
namespace SAV.Inner

/-- Conclusions of the geometric patch lemma. -/
structure Results [NNData] (X : AV) (w : World) (z : X)
    (n : Fin X.g → ℕ) (ρ : Fin X.g → ℝ)
    (L : ℕ) (f : Fin X.g → X → ℂ) : Prop where
  count : {x ∈ zeros f | X.chord w x z < 1}.ncard = ∏ i, n i
  radius {x} : x ∈ zeros f → X.chord w x z < 1 →
    ∀ i, w.v (X.param.eval (x-z) i) = ρ i
  transverse {x} : x ∈ zeros f → X.chord w x z < 1 →
    X.TransverseAt x L f
  separated {x y} :
    x ∈ zeros f → X.chord w x z < 1 →
    y ∈ zeros f → X.chord w y z < 1 →
    (∀ i, w.v (X.param.eval (x-z) i - X.param.eval (y-z) i) < ρ i) → x = y

class PatchKit [NNData] : Prop where
  patch {X : AV} [X.Standard] [X.Algebraic] {w : World} [Mist.Ultra w.v]
    {z : X} {j : X.ι} (hd : X.param.Disc w 1) (hs : X.slack w = 1) (hj : X.Peak w z j)
    {n : Fin X.g → ℕ} {c : ℂ} {ρ : Fin X.g → ℝ}
    (hn : ∀ i, 0 < n i) (hu : ∀ i, w.v (n i : ℂ) = 1)
    (hc : 0 < w.v c) (hc' : w.v c < 1)
    (hp : ∀ i, 0 < ρ i) (scale : ∀ i, ρ i ^ n i = w.v c)
    {N : ℕ} (hN : 0 < N) (hw : ∀ i, n i * X.wt i ≤ N)
    {L : ℕ} {f t : Fin X.g → X → ℂ}
    (hf : ∀ i, f i ∈ X.forms L)
    (ht : ∀ i, t i ∈ X.forms L)
    (jets : ∀ i (α : Fin X.g →₀ ℕ), α.weight X.wt ≤ N →
      coeff α (Mark.jet X z j L (t i)) = coeff α (binomial i (n i) c))
    (bound : ∀ i x, X.fee 1 L w (f i) x ≤ 1)
    {B : ℝ} (hB : B < w.v c)
    (approx : ∀ i, ∀ s ∈ w.disc ρ,
      X.fee 1 L w (f i - t i) (z + X.param.disc w s) ≤ B) :
    Results X w z n ρ L f

end SAV.Inner
