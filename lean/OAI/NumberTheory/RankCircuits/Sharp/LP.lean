module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Credit to the Lean and Mathlib authors. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP
open Real Filter

structure Pair where
  /-- cost (scaled height excess) -/
  x : ℝ
  /-- deficit (scaled information shortfall) -/
  d : ℝ

/-- State space at an expansion parameter and width. -/
abbrev Region := ℝ → ℝ → Set Pair

/-- Two point exchange, from input high/low to output high/low. -/
structure Exchange (k g : ℝ) (h l h' l' : Pair) (t : ℝ) : Prop where
  nonneg : 0 ≤ t
  cost : h'.x + l'.x ≤ h.x + l.x + g * (1 + t)
  copy : h'.d ≤ l.d + k
  shiftH : h'.d ≤ h.d - t + k
  shiftL : l'.d ≤ l.d + t + k

/-- Seed law at one width. -/
structure AtWidth (H L : ℝ → Set Pair) (X K : ℝ) : Prop where
  high : ∃ D : ℝ, ∀ u ∈ Set.Icc 0 1, (∀ h ∈ H u, 0 ≤ h.x ∧ -1 ≤ h.d) ∧ ∃ h ∈ H u, h.x ≤ 0 ∧ h.d ≤ D
  low : ∀ v ∈ Set.Icc 0 2, (∀ l ∈ L v, 0 ≤ l.x ∧ -1 ≤ l.d) ∧
    ∃ l ∈ L v, l.x ≤ X ∧ l.d ≤ K
  exchange : ∀ u ∈ Set.Icc 0 1, ∀ v ∈ Set.Ioc u 2, ∀ h ∈ H u, ∀ l ∈ L v,
    ∃ h' ∈ H u, ∃ l' ∈ L v, ∃ t, Exchange (K * log (8 / (v-u))) (v-u) h l h' l' t

/-- Asymptotic width-uniform seed law. -/
def Seed (R : Region) (X K : ℝ) : Prop :=
  ∀ᶠ w in atTop, ∃ L, AtWidth (fun u => R u w) L X K

/-- Cofinal attainability in componentwise order. -/
def Reach (R : Region) (x d : ℝ) : Prop :=
  ∃ᶠ w in atTop, ∃ u ∈ Set.Icc 0 1, ∃ h ∈ R u w, h.x ≤ x ∧ h.d ≤ d

/-- One Hard step. `M` is order scale. `c` is extra charge, used for coarse iteration. -/
def Hard (R : Region) (M C : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ g : ℝ, C ≤ g → ∀ᶠ w in atTop,
    ∀ u ∈ Set.Icc 0 1, ∀ h ∈ R u w, ∃ w', w ≤ w' ∧ ∃ h' ∈ R u w',
      h'.d ≤ exp (-g) ∧
      h'.x ≤ h.x + (C * g^4) * (max 0 h.d + exp (-g) + M⁻¹) + c g

/-- One Soft step with two outputs, updated and clipped. `p` is relative bandwidth. -/
def Soft (R : Region) (p C : ℝ) : Prop :=
  ∀ g : ℝ, C ≤ g → ∀ W : ℝ, ∀ᶠ w in atTop,
    ∀ u ∈ Set.Icc 0 1, ∀ h ∈ R u w,
    ∃ w', W ≤ w' ∧ ∃ h' ∈ R u w',
    ∃ w'', W ≤ w'' ∧ ∃ h'' ∈ R u w'',
    ∃ t : ℝ, 0 ≤ t ∧
      t ≤ h.d + exp (-g) ∧
      h'.d ≤ h.d - t + exp (-g) ∧
      h'.d ≤ C * g ∧
      h'.x ≤ h.x + exp (-g) * (1 + t) ∧
      h''.d ≤ t + exp (-g) ∧
      h''.x ≤ h.x + C * p * g

structure Solution : Prop where
  /-- Coarse bound, at cost O(t) and exponential accuracy. -/
  coarse : ∀ C : ℝ, 1 ≤ C →
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ᶠ t : ℝ in atTop, ∀ M : ℝ, exp (t/10) ≤ M →
      ∀ R X K, 0 ≤ X → X ≤ C*t → 1 ≤ K → K ≤ C*t →
      Seed R X K →
      Hard R M C (fun g => C * (t + g)) →
      Reach R (D*t) (exp (-10*t))
  /-- Sharp bound, with absolute dependence only on the update constant. -/
  sharp : ∀ C : ℝ, 1 ≤ C →
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (M p : ℝ), 1 ≤ M → 0 < p → p ≤ 1 →
      ∀ R X K, 0 ≤ X → 1 ≤ K →
      Seed R X K → Hard R M C (fun _ => 0) → Soft R p C →
      ∀ g : ℝ, 1 ≤ g →
        Reach R (X + D * (p * log (3/p) + g^6 / M)) (exp (-g))

/-!
## Intended proof of Solution

Here are details so another member can prove this independently.

### Seed

AtWidth. For each region H(u) etc define B(s) inf objective x+s*(d+1), s≥0.
Finite nonnegative nondecreasing. B_H(s)≤s(D+1); B_L(s)≤X+s(K+1).

For 0<κ<1, s>0, g=v-u=(1−κ)s (u≤1, v≤2):

    B_H(2s)−B_H(s) ≤ κ⁻¹ (B_L(2κs)−B_L(κs)) + 3s*k+g

by Exchange. Indeed output objectives at 2s (H) and κs (L) sum ≤ input at
s (H) and (1+κ)s (L), plus error, as

    2(d_H'+1)+κ(d_L'+1) ≤ d_H+1+(1+κ)(d_L+1)+3k−(1−κ)t.

Then take inf, use B_L concavity.

Desired conclusion: for large n and η=2^-n, there is u with

    B_H(η) ≤ ((1+η)/(1−η)) X + C (n+1) η K

with absolute C. Proof κ=1−η. Take N≫1.
Use i from 0 through N−1; s_i=η*2^(−(i+1)); g=η*s_i.
Integers Q=2^(2n+N), q=2^(n+N). Sum above inequality over u=j/Q, j<Q.
RHS L increments nonnegative, so can replace v=(j+2^(N−i−1))/Q by j'/Q,
summing j'<Q+q. Sum even over i, interchange and telescope.

This bounds sum B_H(η) minus B_H(η2^-N) over j<Q; average to get one j.
Use pointwise upper bounds above on B_L(κη) and B_H(η2^-N) to conclude,
choosing N initially so (D+1)*2^-N≤K.

Thus stated bound (enlarge C). For Seed, use at each large w and pick pairs
objective near bound (again enlarge C). Thus

    Reach R Y (Y/η)

for Y=bound. Also Reach(x,d) implies 0≤x and -1≤d.

### Coarse

Seed reach n=2 gives both O(t). Hard gives from Reach at any g≥C,

    Reach R (x+C*g^4*(max 0 d+exp(-g)+1/M)+c(g)) (exp(-g)).

Use at C, then 20*log t, then 10t to conclude, all charges O(t).

### Sharp

Put G=100(C+log(3/p)), δ=exp(−G/2)≤p.

Seed reach n big: Reach (X+p) d₀ for some d₀. Need reduce d cheaply.
Soft gives immediate reach step

    Reach (x + exp(−g)*(2+d)) (Cg)

for g≥G. Thus from d₀≤C(G+N), apply for g=G+n at n=N−1,…,0, reach

    (X+O(p), CG).

Charges bounded e.g. by exponential potential. Now minimize x+δ*d
over reachable pairs up to tolerance δ². So optimum pair has
x≤X+O(pG). Soft at G gives clipped pair

    Reach (x+C p G) (10δ).

Indeed otherwise for cofinally many pairs we have update with t≥9δ.
Updated d'≤d−t+δ². x'≤x+δ²*(1+t). Thus improves objective > tolerance
(take cluster t, or use monotone weight cancellation via inf at width;
or ensure d≤CG in minimand then use cofinal pigeonhole).

Or simpler: minimize with δ^0.5 weight over d≤CG; then x' increment
≤δ²*(2+CG)≤δ^1.5 uniformly, d falls ≥8δ.

Thus solved through g=G/4. Use Hard with g≥C increasing by 1
to reach exp(−g). Each step costs O(exp(−g/2)+g^4/M),
total O(p+g^6/M).
-/

end OAI.NumberTheory.RankCircuits.Sharp.LP
