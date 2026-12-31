module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Pad

/-!
# Quantitative pairing theorem (statement)

Rather than phrasing the pairing results for multiple different orders of
limits, we give a quantitative version. Errors are in length units,
not scaled by the register size; masses too are taken in length units.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
variable {b c : Base S} {s t : Format} {x : Station b s} {y : Station c t}

/-- Properties of the result of playback. -/
structure Pad.Output (d : Pad x y) (u : d.Req)
    (q : Program y.box) (hb : len S q.bat = 1) (e : ℝ) : Prop where
  gap : Gap x.price (u.play q hb) e
  pos : x.screen.ClosePos (b.cat.pack (low x.price (u.play q hb))) e
  mass : x.price.mass (low x.price (u.play q hb)) ≤ d.size + e
  range : x.price.Icc (-1) 2 (low x.price (u.play q hb))
  masks : ∀ k, IsLow x.price (u.play q hb) k →
    x.Fits (fun i => q.second (d.masks i t.box)) ⟨_, (u.widen q hb).arrow ≫ₐ k⟩ e


/-- Low of restriction of a sensor to the program cut minus whole low. -/
def Pad.sensor (d : Pad x y) (q : Program y.box)
    (z : Request b (q.wire ⊗ₒ d.reg)) (χ : b.cat → ℝ) : ℝ :=
  χ (low x.price (x.seed.composite q z.arrow)) - χ (low x.price z.arrow)

/-- Matching the prescribed masks; no need for grid-epic here. -/
structure Pad.Sensor (d : Pad x y) (q : Program y.box)
    (z : Request b (q.wire ⊗ₒ d.reg)) (e : ℝ) : Prop where
  pos : x.grid.Pos z.tgt
  mask (i) : (len x.coeff).sbDist
    (x.real.sub (q.extendSecond (d.masks i t.box))) (x.seed.output z.arrow i).ker ≤ e

/-- Estimates at a pair of stations. -/
structure Estimates (x : Station b s) (y : Station c t) (M : ℝ) : Prop where
  cost {χ : b.cat → ℝ} {a : S} {U : x.layout.Mask a} {u e} (p : Run x) :
    p.Sound χ → 0 ≤ e → x.Partial U u e → p.score (U s.box) ≤ 2 * e →
    |χ (b.cat.unpack u.tgt) - len S (p.p.after (U s.box)).quot| ≤ M * e
  output {ψ : c.cat → ℝ} (d : Pad x y) {u e}
      (q : Run y) (hq : q.Sound ψ) :
    d.Duplex e → d.swap.Tracks q e → d.Partial u e →
    d.Output u q.p hq.battery (M * e)
  sensor {χ : b.cat → ℝ} {ψ : c.cat → ℝ} (d : Pad x y) {u e}
      (q : Run y) (hq : q.Sound ψ) {z} :
    IsCharge χ → (∀ X, |χ X| ≤ x.price.mass X) →
    d.Duplex e → d.swap.Tracks q e → d.Partial u e → d.Sensor q.p z e →
    Gap x.price z.arrow (M * e) ∧ Gap x.price (x.seed.composite q.p z.arrow) (M * e) ∧
      |χ (d.listen u q hq) - d.sensor q.p z χ| ≤ M * e
  playback {χ : b.cat → ℝ} {ψ : c.cat → ℝ} (d : Pad x y) {u e}
      (p : Run x) (q : Run y) (hq : q.Sound ψ) :
    p.Sound χ → d.Duplex e → d.Tracks p e → d.swap.Tracks q e →
    d.Partial u e → |χ (d.listen u q hq) - d.read p q| ≤ M * e
  copies {χ : b.cat → ℝ} {ψ : c.cat → ℝ} (d d' : Pad x y) {e e'}
      (p : Run x) (q : Run y) :
    p.Sound χ → q.Sound ψ →
    d.Duplex e → d.Tracks p e → d.swap.Tracks q e →
    d'.Duplex e' → d'.Tracks p e' → d'.swap.Tracks q e' →
    d.Copies d' (e + e') → |d.read p q - d'.read p q| ≤ M * (e + e')


def Works (s t : Format) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    {b c : Base S} {x : Station b s} {y : Station c t},
    x.Good → y.Good → Estimates x y M

/-- Uniqueness estimate. -/
def UniqueEstimate (s : Format) (a b M : ℝ) : Prop :=
  ∀ {D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E] {P : Price D}
    {R : Screen s D E}, R.Projects P →
    ∀ {e : ℝ}, 0 ≤ e → ∀ {X Y Z : D.ac} (f : Mor X Y) (g : Mor X Z),
      R.ClosePos X e → R.ClosePos Y e → R.ClosePos Z e →
      P.Icc a b (D.unpack X) → P.Icc a b (D.unpack Y) → P.Icc a b (D.unpack Z) →
      (∀ i, len E (((R.view i).map f).range.quot) ≤ e) →
      (∀ i, len E (((R.view i).map g).range.quot) ≤ e) →
      (∀ i, (len E).sbDist ((R.view i).map f).ker ((R.view i).map g).ker ≤ e) →
      ∀ {χ : D → ℝ}, IsCharge χ → (∀ W, |χ W| ≤ P.mass W) →
        |χ (D.unpack Y) - χ (D.unpack Z)| ≤ M * e

/-- There is an error factor working uniformly by format. -/
class QuantAPI : Prop where
  bound (s t : Format) : ∃ M, Works s t M
  unique (s : Format) (a b : ℝ) : ∃ M, 0 ≤ M ∧ UniqueEstimate s a b M

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
