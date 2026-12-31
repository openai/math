module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence

/-!
# Listening via actual positive cokernels

Station/session wrappers for MS `pairing:617–628`. With a speaking
program in Y, and **any** positive partial presentation in X for the
amplified masks: listen by cutting a cone at phase 1/2. The high
part is positive[1] and low is positive (thus the triangles exhibit
a cokernel among positives if we have the MS width vanishing). Low
gives again a positive partial presentation, for the program-denominator
masks. Low reads the pairing for all powered X charges.

See `CutAPI` (closed in `CutAPI.CadenceCutClosure`).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence

open scoped Ac
open Filter Topology

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {b c : Base S} {s t : Format} (U : UFrame ℕ)

structure Presents (x : Station b s) {a : ℕ → S}
    (r : ∀ n, Request b (a n)) (V : ∀ n, x.layout.Mask (a n)) : Prop extends
    Positive U x (a := Ac.piObj a) r where
  ker (i) : Tendsto (fun n =>
    (len _).sbDist (x.real.sub (V n i)) (x.seed.output (r n).arrow i).ker) U.f (𝓝 0)

structure CutPhase (x : Station b s) (T : ℕ → b.cat) (k : ℤ) : Prop where
  phases : ∃ l h, ∀ᶠ n in U.f, x.price.Ioc l h (T n)
  pos (i j) : j ≠ -k →
    Tendsto (fun n => len _ (obs (x.grid.eval i) (T n) j)) U.f (𝓝 0)

variable {x : Station b s} {y : Station c t} (g : Session x y)
    (ψ : c.cat → ℝ) (q : Program y.box)

abbrev RawArrow := ∀ n, Request b (q.wire ⊗ₒ (g.pad n).reg)

variable (r : RawArrow g q)

abbrev Incoming : Prop :=
  Presents U x r (fun n i => q.extendSecond ((g.pad n).masks i t.box))

abbrev intoCut (n) := x.seed.composite q (r n).arrow

abbrev cutHigh (n) :=
  x.price.upper (1/2) (b.cat.coneObj (intoCut g q r n).untri)
abbrev cutLow (n) :=
  low x.price (intoCut g q r n)

structure Heard : Prop where
  high : CutPhase U x (cutHigh g q r) 1
  low : CutPhase U x (cutLow g q r) 0
  presents (k : ∀ n, Mor (r n).tgt (b.cat.pack (cutLow g q r n))) :
    (∀ n, IsLow x.price (intoCut g q r n) (k n)) →
    Presents U x (a := fun n => q.wire ⊗ₒ (g.pad n).reg)
      (fun n => ⟨_,(r n).arrow ≫ₐ k n⟩)
      (fun n i => q.second ((g.pad n).masks i t.box))
  mass : Tendsto (fun n =>
    max 0 (x.price.mass (cutLow g q r n) - (g.pad n).size)) U.f (𝓝 0)
  charge (χ) : Powered g.bank x χ →
    Tendsto (fun n => χ (cutLow g q r n)) U.f (𝓝 (g.pair χ ψ))

structure Clear (x : Station b s) : Prop where
  unique {a : ℕ → S} {r r' : ∀ n, Request b (a n)} {V} :
    Presents U x r V → Presents U x r' V → ∀ {M : ℝ} {χ : b.cat → ℝ},
      IsCharge χ → (∀ X, |χ X| ≤ M * x.price.mass X) →
      Tendsto (fun n =>
        χ (b.cat.unpack (r n).tgt) - χ (b.cat.unpack (r' n).tgt)) U.f (𝓝 0)
  widen {a : ℕ → S} {Y : S} {r : ∀ n, Request b (Y ⊗ₒ a n)} {V}
      {q : Program Y} (h : len S q.bat = 1) :
    Presents U x r V →
      Presents U x (fun n => (r n).widen q h)
        (fun n i => q.extendSecond (V n i))

variable [TensorMeasured S]

structure Listener : Prop where
  column (j) : ∃ r, Presents U x r (fun n => (g.pad n).col j)
  heard {Q : Batteries S} {ψ q} {r : RawArrow g q} :
    Q.Enough → Powered g.bank y ψ →
      Speaks U g.swap Q ψ q → Incoming U g q r → Heard U g ψ q r

class CutAPI : Prop where
  clear {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    {b : Base S} {s} {x : Station b s} {U} : x.Good → Clear U x
  listener {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    {b c : Base S} {s t} {x : Station b s} {y : Station c t}
    {g : Session x y} {U : UFrame ℕ} :
    g.Good → U.f ≤ atTop → Listener U g

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cadence
