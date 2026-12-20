module

public import OAI.NumberTheory.ShaAV.NN.Theory
public import OAI.NumberTheory.ShaAV.Metric.API
public import OAI.NumberTheory.ShaAV.Disc.Defs
public import OAI.NumberTheory.ShaAV.Inf.Group

/-!
# Interpolation on translated packets: good-place interface

Each mark `z` is a point of `X`, with a choice of projective frame `i`
peaking at `z`. We prescribe weight-bounded jets in the parameters given by
the **same** formal chart at zero translated by each mark; in the chosen frame
the evaluation is the polynomial applied to affine coordinates of the translated
formal arc.

At a good world (controlled by `slack`, `Disc` and `GoodJet`), `PacketKit`
says we can interpolate arbitrary integral packet targets at pairwise
separated marks by one homogeneous polynomial of prescribed degree, over
the valuation ring. At one mark the degree condition is `m + X.jetSlack + 2 ≤ L`.
At multiple marks we accept the additional cost of separators. We also give
a variant interpolating at a test point through weight `X.e` (in particular
prescribing a first jet), for a further degree cost independent of the mark
packet radius.
-/

public section
namespace SAV

open OAI.NumberTheory.RankCircuits.EC
open MvPowerSeries

namespace Packet

/-- The polynomial realizes a packet target. -/
@[expose]
def Fits [NNData] (X : AV) (f : MvPolynomial X.ι ℂ) (z : X) (i : X.ι)
    (R : ℕ) (y : MvPowerSeries (Fin X.g) ℂ) : Prop :=
  ∀ d : Fin X.g →₀ ℕ, d.weight X.wt ≤ R →
    coeff d (MvPolynomial.aeval ((X.lift z + X.param.arc 0).aff i) f) = coeff d y

end Packet

class PacketKit [NNData] : Prop where
  interpolate (X : AV) [X.Standard] [X.Algebraic]
      {q : Nat.Primes} (e : OAI.NumberTheory.ShaFiniteness.Pad q)
      (hs : X.slack (.fin e) = 1) (hd : X.param.Disc (.fin e) 1) (hg : X.GoodJet q)
      {M : Type} [Fintype M] (z : M → X) (i : M → X.ι)
      (hi : ∀ a, X.Peak (.fin e) (z a) (i a))
      (sep : Pairwise fun a b ↦ 1 ≤ X.chord (.fin e) (z a) (z b))
      {L : ℕ} (m : ℕ)
      (hL : m + X.jetSlack + 2 +
        (Fintype.card M - 1) * (m * X.e + 1) ≤ L)
      (y : M → MvPowerSeries (Fin X.g) ℂ)
      (hy : ∀ a d, (World.fin e).v (coeff d (y a)) ≤ 1) :
      ∃ f : MvPolynomial X.ι ℂ, f.IsHomogeneous L ∧
        (∀ d, (World.fin e).v (f.coeff d) ≤ 1) ∧
        (∀ a, Packet.Fits X f (z a) (i a) (m * X.e) (y a))
  mix (X : AV) [X.Standard] [X.Algebraic]
      {q : Nat.Primes} (e : OAI.NumberTheory.ShaFiniteness.Pad q)
      (hs : X.slack (.fin e) = 1) (hd : X.param.Disc (.fin e) 1) (hg : X.GoodJet q)
      {M : Type} [Fintype M] (z : M → X) (i : M → X.ι)
      (hi : ∀ a, X.Peak (.fin e) (z a) (i a))
      (sep : Pairwise fun a b ↦ 1 ≤ X.chord (.fin e) (z a) (z b))
      (t : X) (j : X.ι) (hj : X.Peak (.fin e) t j)
      (sep_t : ∀ a, 1 ≤ X.chord (.fin e) (z a) t)
      {L : ℕ} (m : ℕ)
      (hL : m + X.jetSlack + 2 +
        (Fintype.card M - 1) * (m * X.e + 1) + (X.e + 1) ≤ L)
      (y : M → MvPowerSeries (Fin X.g) ℂ)
      (hy : ∀ a d, (World.fin e).v (coeff d (y a)) ≤ 1)
      (v : MvPowerSeries (Fin X.g) ℂ) (hv : ∀ d, (World.fin e).v (coeff d v) ≤ 1) :
      ∃ f : MvPolynomial X.ι ℂ, f.IsHomogeneous L ∧
        (∀ d, (World.fin e).v (f.coeff d) ≤ 1) ∧
        (∀ a, Packet.Fits X f (z a) (i a) (m * X.e) (y a)) ∧ Packet.Fits X f t j X.e v

end SAV
