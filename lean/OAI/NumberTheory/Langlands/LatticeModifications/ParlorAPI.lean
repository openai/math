module

public import OAI.NumberTheory.Langlands.LatticeModifications.Summit
public import OAI.NumberTheory.Langlands.LatticeModifications.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome.TradesFull.TradeFull
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Vent

/-!
# Peak sampler deals

A geometric template interface for selling the peak campaign.
Gives **single-stage** estimates simultaneously usable
for all sufficiently thick seasons, with uniformity in masks,
or along a chosen ultrafilter in the leakage estimate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Season

open scoped Duo in
abbrev boothAction {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {f : Fan S} (e : Season f F) : MulAction R.JAll e.Pair := inferInstance

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Season

namespace OAI.NumberTheory.Langlands.LatticeModifications.Summit

open AG Wall Worth Filter _root_.Topology
open scoped Duo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Mask S} (σ : Summit t Ω)

abbrev WeakGrade (i : σ.F.I) (G : EPicR (σ.X i).farm.special.gd) : Prop :=
  G ∈ (σ.X i).farm.special.gd.weak

abbrev Covers (i) (G : EPicR (σ.X i).farm.special.gd) (x : S.clock.PeakWidth)
    (d : VDivR (σ.X i).farm.param) (r : ℝ) : Prop :=
  σ.WeakGrade i (r • G - (t.air.grade (σ.X i) x - (σ.X i).farm.cl d))

abbrev Rep (i) (d : VDivR (σ.X i).farm.param) (f : σ.O.Fee) : Prop :=
  σ.F.bunker.fee i d = f

abbrev one (i) : VDivR (σ.X i).farm.param :=
  (t.air.season 0).L⁻¹ • VDivR.scalar _

abbrev boothHoriz (i : σ.F.I) (w : t.air.shape.Panel → ℝ) : EPicR (σ.X i).farm.special.gd :=
  (σ.X i).farm.hrz (-(t.air.shape.signed w))

abbrev boothWeight (a : Mask S) :=
  letI := σ.A.D.action
  fun r : PlaqueRoot σ.A.D.plaques =>
    l.fare (Ω ⊓ a) r.S / (l.geometry.pi Unit).vol.real (↑r.K)

variable [Vent]

/-- Cost ceiling for selling a dome booth on a selector. -/
def Budget (i) (G : EPicR (σ.X i).farm.special.gd)
    (Φ : VDivR (σ.X i).farm.param) (a : Mask S) (q : ℝ) : Prop :=
  letI := σ.A.D.action
  ∀ n, t.fan.P ≤ n → ∀ δ > 0, ∀ ζ > 0,
    letI := (t.air.season n).boothAction
    ((σ.X i).dome.booth (σ.boothHoriz i) (t.air.season n) G Φ δ).OpenForSale
      (Sampling.VG l.field.K) (σ.boothWeight a)
      (2 * S.clock.totalDim) ((q + ζ) * ↑(2 * S.clock.totalDim).factorial)

structure Deals (selected : σ.O.Sale → Prop) : Prop where
  /-- Warm pair. Use the same sampler grade, with
  larger scaling allowed in the first slot.
  Uniform in masks even before taking a limit toward the peak. -/
  heat {x y f g} {m : ℝ} : σ.O.weak y g → 1 ≤ m →
    σ.O.weak (m • y - x) (m • g - f) → ∀ ε > 0,
    ∃ i G d e, σ.WeakGrade i G ∧ σ.Rep i d f ∧ σ.Rep i e g ∧
      (∀ᶠ x' in 𝓝 x, σ.Covers i G x' d m) ∧
      (∀ᶠ y' in 𝓝 y, σ.Covers i G y' e 1) ∧
      ∀ a, σ.Budget i G (σ.one i) a ((σ.O.gross y + ε) * mass Ω a)
  /-- Special case. -/
  ceiling {y} : σ.O.wide y → ∀ ε > 0,
    ∃ i G, σ.WeakGrade i G ∧
      (∀ᶠ y' in 𝓝 y, σ.Covers i G y' 0 1) ∧
      ∀ a, σ.Budget i G (σ.one i) a ((σ.O.gross y + ε) * mass Ω a)
  /-- Crude finite cost for a fee, locally uniform in all widths. -/
  detector {f} : f ∈ σ.O.costs →
    ∃ i d, σ.Rep i d f ∧
      ∀ X : ℝ, ∃ G, σ.WeakGrade i G ∧
        (∀ x, ‖x‖ ≤ X → σ.Covers i G x d 1) ∧
        ∀ a, ∃ q, σ.Budget i G (σ.one i) a q
  /-- Sell a leak witness on a selector in one stage,
  uniformly on an ultrafilter member. -/
  dribble (U : UFrame (ℕ × Mask S)) : (∀ᶠ a in U.f, 0 < mass Ω a.2) →
    ∃ u, selected u ∧ ∀ x f g p, u.leak x f g p →
    ∃ i G d e, ∃ k : ℝ,
      σ.WeakGrade i G ∧ 0 < k ∧ σ.Rep i d f ∧ σ.Rep i e g ∧
      VDivR.Effective (e - d) ∧ VDivR.Effective (d + k • σ.one i - e) ∧
      (∀ᶠ x' in 𝓝 x, σ.Covers i G x' e 1) ∧
      ∀ᶠ a in U.f, σ.Budget i G (e - d) a.2 (p * mass Ω a.2 / k)

end OAI.NumberTheory.Langlands.LatticeModifications.Summit
