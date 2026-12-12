module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CircleTransport
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Eval
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws

/-!
# Continuity of the action, seed version

*Arithmetic estimates* Lemma 11.3, *p-adic Schanuel* §8.1 continuity. See also `Ripple`.
Seed expressions after taking cloud limit. Here package
the continuity assertions, including *quantitative uniformity*
over bounded prescriptions and over replica numbers (the
quantifier order is important). We can use this both at individual
leaves, where template products and Q wires followed by gates
fit in the seed syntax, and after interpolations.

Note on auxiliary factors: the budget in the seed certificate
`bound` harmlessly includes origins and passive factors in
the dimension charge. If the latter are truly passive, tensor
them after the estimate. The waveform certificate `wave` is
more flexible, includes *no* dimension requirement on modes
and passive registers, and uses the metric hypotheses directly.

As in `Ripple`, R = signal; divide by the square root of
replica number for paper units before scaling. For §11.3, at
fixed k, continuity in raw units and in macroscopic units are
equivalent. Charge is tick.

Thanks: this whole project and its priors, in particular
the cloud syntax of `FourierGates`, `PeriodBounds` and `VolumeComparison`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open CompositeHeights FourierGates VolumeComparison
open OAI.NumberTheory.Transcendence.Schanuel Presentation Filter

variable {K ι : Type} [Field K]

/-- Compatibility of variation in the phases with seed syntax. -/
structure Reverb [OperatorBounds] (N : ℕ) (ε δ R : ℝ)
    (ℓ : PrescribedBranch K) (σ : K →+* ℂ) (F : Pod ι)
    (P : ∀ X : Reg ι, Fleet Bool K X → Prop) : Prop where
  wave : Wave N ε δ R ℓ σ F P
  fluid {X : Reg ι} (x : Seed (Fleet Bool K) X) (hx : x.All P) :
    Fluid F.b.U (fun t => x.eval F.C (ℓ.play F.b σ t))
  bound {X : Reg ι} (x : Seed (Fleet Bool K) X) (hx : x.All P)
    {k : ℝ} {L : ℕ} (kpos : 0 < k)
    (crew : Crew F.b.step F.b.U k R N X)
    (depth : x.depth ≤ N)
    (tepid : x.Tepid F.b.U L (N*k))
    (hL : 1 < L) (h : FlagTests.FlagTemplateLaws F.C)
    (t t' : ι → Spin) (near : ∀ᶠ i in F.b.U, dist (t i) (t' i) ≤ δ) :
    dist (x.eval F.C (ℓ.play F.b σ t)) (x.eval F.C (ℓ.play F.b σ t')) ≤ ε * R

lemma Reverb.weaken [OperatorBounds] {N : ℕ} {ε δ R : ℝ}
    {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {F : Pod ι}
    {P Q : ∀ X : Reg ι, Fleet Bool K X → Prop}
    (h : Reverb N ε δ R ℓ σ F P) (q : ∀ X g, Q X g → P X g) :
    Reverb N ε δ R ℓ σ F Q where
  wave := h.wave.weaken q
  fluid x hx := h.fluid x (hx.imp q)
  bound x hx := h.bound x (hx.imp q)

open PuiseuxBounds MarkedSystems

/-- Uniform reverb for the actual steps. `Ripple` also records
that the evaluations are honest (the formal inverses evaluate,
with controlled norms in both directions, at the cost rates). -/
structure Reverbs : Prop extends Ripple where
  reverb [OperatorBounds] {A I : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
    {B : I → Build A} {m : Option (Sheet A)} {V : I → Finset A} {a : Rig B}
    {L : ℕ} {σ : qbar →+* ℂ} {S : Bool → ℝ} (surf : Surface m V a L σ S)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {K : Type} [Field K] (φ : K →+* qbar)
      (ℓ : PrescribedBranch K), ℓ.d = a.e → ℓ.S = S →
      ∀ {ι : Type} (F : Pod ι) {R : ℝ}, 0 < R →
      Reverb N ε δ R ℓ (σ.comp φ) F (Built m V a L α β R φ F)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
