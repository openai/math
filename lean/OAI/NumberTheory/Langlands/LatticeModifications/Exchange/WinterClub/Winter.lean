module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm.Layers

/-!
# Geometric inputs for Exchange: Winter Club

A bare Deal plus two paid Deals, with comparisons through the bare one.
Criteria uniform in observations. Input to `Spikes` and `Bin` after
batching; see results in `Camp.WinterPractice`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.WinterClub

open Pair Party Rink Warm Filter
open scoped Ac

universe u v

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type} [GeneralizedBooleanAlgebra M] [Finite ι]
  {x : Hall.{u} S} {y : Hall.{v} S} {xb : Hall S} {yp : Hall S}
  {τ : Type} [Finite τ] {d : τ → ℕ} {p : Panel d} {b : Budget}
  {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  (g : Game x y M ι) (D : Course W (Box p b)) (c : Collar W)
  (bare : Deal y xb M) (plus : Deal yp xb M)
  (wx : xb.ix → W) (wy : y.ix → W)
  (pos : xb.ix → ℝ → ι → ℂ)

/-- Predicate on payment-to-bare comparison arrows (at a fee). -/
abbrev Ramp (a : Hall S) (p : Hall S) :=
  ∀ (i : a.ix), ℝ → ∀ k : p.ix, Mor (p.wire k) (a.wire i) → Prop

variable
  (XP : Ramp xb x) (YP : Ramp y yp)
  (Ω : M) (area : M → ℝ)
  (value n : ℝ)


/-- Base camp: bare and X-paid Deals. -/
structure Camp : Prop where
  game_good : ∃ bank, g.d.batch.Good bank
  bare_good : ∃ bank, bare.batch.Good bank
  cover : x.batch.Covers
  whole (j) : len S (y.wire j) = D.P (wy j)
  mass (j i ω) : bare.mass j i ω = area ω * D.B (wx i + wy j)
  paid {i z k e} : XP i z k e → ∀ j ω,
    g.d.mass j k ω = area ω * (D.B (wx i + wy j) - D.G (wx i + wy j) z)
  pull {i z k e} : XP i z k e → ∀ j ω,
    (y.wire j ◁ₐ e).pull (bare.ker j i ω) = g.d.ker j k ω
  euler {i z k e} : XP i z k e → ∀ Z,
    (x.atom k).euler Z = MvPolynomial.eval (pos i z) (g.χ Z)
  axis {i z k e} : XP i z k e → pos i z g.i = z
  step {i z k e} : XP i z k e → feeStep g (pos i z) = pos i 0
  yaw (i) : ∃ k e, XP i 0 k e ∧ e.IsIso
  unit : UnitWeights D

/-- Y price booth at scale n. -/
structure Pass (m : Mosaic y p) : Prop where
  ticket : ∃ P, Ticket g.batch (m.booth b P) (D.T / n ^ g.m)
  width (j) : wy (m.tile (face j)) = n • D.v j

/-- Spike inputs, with Camp. -/
structure Alpine : Prop where
  rays (p : ι → ℚ) : 0 < p g.i →
    ∃ u : ι → ℚ, ∀ᶠ t : ℚ in atTop, ∃ i k e, XP i (p g.i) k e ∧
      pos i (p g.i) = fun j => ((p + t • u) j : ℂ)
  passes : ∃ᶠ n : ℝ in atTop, ∃ m, Pass g D wy n m

/-- Y-paid Deal; carrier test in the bare Deal over a region. -/
structure Inner : Prop where
  plus_good : ∃ bank, plus.batch.Good bank
  bound {i j z l f ω} : 0 < z → 0 < z + c.shift → ω ≤ Ω → YP j z l f →
    maskCost ω (bare.ker j i) (f ▷ₐ xb.wire i).range ≤
      area ω * (D.B (wx i + wy j) - c.G (wx i + wy j) z)
  pull {j z k e} : YP j z k e → ∀ i ω,
    (e ▷ₐ xb.wire i).pull (bare.ker j i ω) = plus.ker k i ω
  carrier {i j z k l e f ω} : 0 < z → 0 < z + c.shift → ω ≤ Ω →
    XP i (z + c.shift) k e → YP j z l f →
    2 * maskCost ω (bare.ker j i) ((y.wire j ◁ₐ e).range ⊔ (f ▷ₐ xb.wire i).range)
      - maskCost ω (bare.ker j i) (f ▷ₐ xb.wire i).range ≤
        area ω * (D.B (wx i + wy j) - c.G (wx i + wy j) z)

variable {σ : Type} {dv : σ → ℕ} {q : Panel dv}

/-- X bare test, with high layers payable. -/
structure Trek (mx : Mosaic xb q) (t : q.Test) : Prop where
  ski : Ski mx t
  bino : Bino D t
  low : wx (mx.tile (t.pt (base t))) = D.x0
  high (k) (i : t.Layer (k+1)) : wx (mx.tile (t.pt i)) = D.high n k
  pay (k) (i : t.Layer (k+1)) : ∃ l e, XP (mx.tile (t.pt i)) (n + c.shift) l e
  flat (k) (i j : t.Layer (k+1)) :
    pos (mx.tile (t.pt i)) (n + c.shift) = pos (mx.tile (t.pt j)) (n + c.shift)

/-- Reader for Y cut and core at all spectators. -/
structure Reader (m : BoothCuts y p) : Prop where
  cut (s : S) : ∃ Z, ∃ f : Mor Z (y.w s), ∀ j, Shows (m.cut j) s f
  core (j) : m.core j ≤ m.cut j
  reads (s : S) : ∃ Z, ∃ f : Mor Z (y.w s),
    (∀ j, Shows (m.core j) s f) ∧
    g.ψ (y.cat.unpack Z) - g.ψ (y.cat.unpack (y.w s)) =
      len S s * (n ^ g.m * value)
  exact_cost (j) : rk (m.core (face j)) = D.P (n • D.v j) - D.R (n • D.v j) n

/-- Paid Y test and coupon as the range of its comparison to bare. -/
structure Trail (m : BoothCuts y p) (up : Mosaic yp p)
    (f : ∀ j, Mor (yp.wire (up.tile j)) (y.wire (m.mosaic.tile j))) : Prop where
  ski (t) : Ski up t
  pay (j) : YP (m.mosaic.tile j) n (up.tile j) (f j)
  image (j) : (f j).range = m.cut j
  edge (s : p.Test) (k z j) :
    f (s.pt j) ≫ₐ m.mosaic.printArrow s k z j =
      up.printArrow s k z j ≫ₐ f (s.pt z)

/-- Gate refinement in bare X at an atom. Kernel loss budget across Ω. -/
def Snow (i : xb.ix) (m : Mosaic y p) (budget : ℝ) : Prop :=
  ∃ P : Finpartition Ω, ∃ r : M → ℝ, ∑ ω ∈ P.parts, r ω ≤ budget ∧
    ∀ ω ∈ P.parts, ∃ gate : Gate i,
      len S gate.battery = 1 ∧ len S gate.input = D.κ * area ω ∧
      ∑ᶠ j : Box p b, rk ((y.wire (m.tile (face j)) ◁ₐ gate.f).pull
        (amp gate.battery (bare.ker (m.tile (face j)) i ω))) ≤ r ω

/-- One-scale tests. -/
def Day (ε : ℝ) : Prop :=
  0 < n ∧ 0 < n + c.shift ∧
  ∃ (σ : Type) (dv : σ → ℕ) (q : Panel dv) (mx : Mosaic xb q) (t : q.Test)
    (m : BoothCuts y p),
    Trek D c wx pos XP n mx t ∧
    Pass g D wy n m.mosaic ∧
    Reader g D value n m ∧
    (∃ up f, Trail YP n m up f) ∧
    Snow D bare Ω area (mx.tile (t.pt (base t))) m.mosaic (ε * n ^ (g.m + g.m))

/-- Bin inputs, with Camp. -/
structure Week : Prop where
  exc : ExcLead (g.m + g.m) g.m D.κ c.R c.G
  scales : ∃ w : ℝ → ℝ, Tendsto w atTop (nhds value) ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ᶠ n : ℝ in atTop,
        ∃ (yp : Hall.{v} S) (plus : Deal yp xb M) (YP : Ramp y yp),
          Inner D c bare plus wx wy XP YP Ω area ∧
          Day g D c bare wx wy pos XP YP Ω area (w n) n ε

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.WinterClub
