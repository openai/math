module

public import OAI.NumberTheory.Langlands.Search.Input
public import OAI.NumberTheory.Langlands.RankedInterval
public import OAI.NumberTheory.Langlands.ScoreLimit
public import OAI.Probability.Langlands.ProbabilityDefs

/-!
# Search theorem statement

Interface `UpperResults`. Given the lower search estimate, Gaussian lift, and upper
relocation routes, we recover a cheap common restriction cut and recognize tests on
it. See P1 fixed:search.

We state results at raw finite limiting mass (source and target masses equal),
using arbitrary rank-limit maps for the score limits. The source map uses `d.U`,
since tests vary at this inner index only (no dependence on scales). The target
map uses `d.W`, on cuts below the restriction cut.

`received` is the limit signal, obtained from the restriction of the lifted test.
Convergence is stated in `HasScore`, i.e. by sandwiching level cuts; capping at
an upper bound for the test also gives convergence of second moments. For split
tests, raw upper tail control is also provided.

`Good` tests have the right law after reception and a one-sided order property.
This class admits positive affine transformations and joins. On it reception
also preserves pair laws. `Credit` certificates are used to recognize generators
as good.

See `SearchOutput` for all conclusions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search

open Probability.Langlands
open Filter Topology

section Signal

variable {I : Type} (U : UFrame I)
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {L₀ S₀ : Type} [CompleteLattice L₀] [Ranked L₀]
  [CompleteLattice S₀] [Ranked S₀] [CutOK S₀]
  (src : (∀ i, Score (L i)) → Score L₀) (sig : (∀ i, Score (L i)) → Score S₀)

/-- Test faithfully received, with one-sided order property. -/
structure Good (f : ∀ i, Score (L i)) : Prop where
  bounded : U.SBounded f
  law : (sig f).law = (src f).law
  mono {g} : U.SBounded g → (∀ᶠ i in U.f, f i ≤ g i) → sig f ≤ sig g

/-- Signal rules at uniformly bounded tests. -/
structure BasicSignal : Prop where
  range {f a b} : (∀ᶠ i in U.f, (f i).InRange a b) → (sig f).InRange a b
  mono {f g} : U.SBounded f → U.SBounded g → (∀ᶠ i in U.f, Split (f i)) →
    (∀ᶠ i in U.f, f i ≤ g i) → sig f ≤ sig g
  congr {f g} : U.SBounded f → (∀ᶠ i in U.f, f i = g i) → sig f = sig g
  constant (a) : sig (fun _ => .constant a) = .constant a
  addConst {f} : U.SBounded f → ∀ a,
    sig (fun i => (f i).addConst a) = (sig f).addConst a
  scale {f} : U.SBounded f → ∀ a, sig (fun i => (f i).scale a) = (sig f).scale a
  superadd {f g} : U.SBounded f → U.SBounded g → sig f + sig g ≤ sig (f + g)
  tests {f g} : U.SBounded f → U.SBounded g → ∀ a,
    (sig f ⊓ Score.constant a).mean + callPayoff (sig g).law a ≤ (src (f ⊔ g)).mean
  call {f} : U.SBounded f → ∀ a,
    callPayoff (sig f).law a ≤ callPayoff (src f).law a

/-- Signal rules with recognition. Does not require `sig` to be defined intrinsically
on source limits. -/
structure SearchSignal : Prop extends BasicSignal U src sig where
  good_constant (a) : Good U src sig (fun _ => .constant a)
  good_addConst {f} : Good U src sig f → ∀ a, Good U src sig (fun i => (f i).addConst a)
  good_scale {f} : Good U src sig f → ∀ a, Good U src sig (fun i => (f i).scale a)
  good_sup {f g} : Good U src sig f → Good U src sig g → Good U src sig (f ⊔ g)
  good_congr {f g} : Good U src sig f → (∀ᶠ i in U.f, f i = g i) → Good U src sig g
  good_approx {f} : U.SBounded f →
    (∀ a < (src f).mean, ∃ g, Good U src sig g ∧ (∀ᶠ i in U.f, g i ≤ f i) ∧
      a < (src g).mean) → Good U src sig f
  sup {f g} : Good U src sig f → Good U src sig g → sig (f ⊔ g) = sig f ⊔ sig g
  add {f g} : Good U src sig f → Good U src sig g → sig (f + g) = sig f + sig g
  pair {f g} : Good U src sig f → Good U src sig g →
    (sig f).pairLaw (sig g) = (src f).pairLaw (src g)

end Signal

variable {I : Type} (d : Setup I)
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)]
  [∀ w, CutOK (S w)]
  (H : ∀ w : d.Ω, Score (L w.2) → Score (S w))
  (h : ∀ w, S w → EReal)
  (x : ∀ w : d.Ω, Tray d.g (d.n w.2) (L w.2))

/-- Stage-wise restricted lattice. -/
abbrev Harbor (w : d.Ω) := RankIcc (bot_le : ⊥ ≤ searchCut d H x w)

/-- Lift restricted to the search cut. -/
def restricted (w : d.Ω) (f : Score (L w.2)) : Score (Harbor d H x w) :=
  (H w f).slice bot_le

section Arrival

variable {S₀ : Type} [CompleteLattice S₀] [Ranked S₀] [CutOK S₀]
  {t : d.Ω → ℝ} (dest : RankLimit d.W (Harbor d H x) t S₀)

/-- Limit signal at any target rank limit. -/
def received (f : ∀ i, Score (L i)) : Score S₀ :=
  dest.score (fun w => restricted d H x w (f w.2))

structure Arrival : Prop where
  receives {f} : d.U.SBounded f →
    dest.HasScore (fun w => restricted d H x w (f w.2)) (received d H x dest f)
  cap {f a b} : (∀ᶠ i in d.U.f, (f i).InRange a b) →
    let r w := restricted d H x w (f w.2) ⊓ Score.constant b
    let y := received d H x dest f
    dest.HasScore r y ∧ (∀ᶠ w in d.W.f, (r w).L2) ∧
      Tendsto (fun w => t w * (r w).pair (r w)) d.W.f (𝓝 (y.pair y))
  second {f} : d.U.SBounded f → (∀ᶠ i in d.U.f, Split (f i)) →
    let r w := restricted d H x w (f w.2)
    let y := received d H x dest f
    Tendsto (fun w => t w * (r w).pair (r w)) d.W.f (𝓝 (y.pair y))

end Arrival

section Reception

variable {L₀ S₀ : Type} [CompleteLattice L₀] [Ranked L₀] [CutOK L₀]
  [CompleteLattice S₀] [Ranked S₀] [CutOK S₀]
  {s : I → ℝ} (orig : RankLimit d.U L s L₀)
  {t : d.Ω → ℝ} (dest : RankLimit d.W (Harbor d H x) t S₀)

/-- Recognition of generators by credit. For a nonnegative split test, it
suffices to approach each nonnegative-strike call from below by credit certificates.
Note calls themselves use raw rank, while credit is normalized. -/
structure Reception : Prop where
  signal : SearchSignal d.U orig.score (received d H x dest)
  of_credit {f} : d.U.SBounded f →
    (∀ᶠ i in d.U.f, 0 ≤ f i) →
    (∀ᶠ i in d.U.f, Split (f i)) →
    (∀ a : ℝ, 0 ≤ a → ∀ b < callPayoff (orig.score f).law a / den L₀,
      ∃ r > b, Credit d H h x a f r) →
    Good d.U orig.score (received d H x dest) f

end Reception

/-- Full output for the common search cut. -/
structure SearchOutput : Prop where
  pos : ∀ᶠ w in d.W.f, 0 < rk (searchCut d H x w)
  size : Tendsto (fun w => rk (searchCut d H x w) / (d.cfg w).mass) d.W.f (𝓝 1)
  size_band :
    ∃ k : ℕ, ∀ᶠ w in d.W.f,
      rk (searchCut d H x w) / tailBase d.g (d.n w.2) ∈
        Set.Icc 1 ((N (d.n w.2) : ℝ)^k)
  cost : Tendsto
    (fun w => h w (searchCut d H x w) * ↑((d.cfg w).Λ / rk (searchCut d H x w) : ℝ))
    d.W.f (𝓝 0)
  l2 : ∀ᶠ w in d.W.f, ∀ f : Score (L w.2), f.L2 → (restricted d H x w f).L2
  lower_tail {f : ∀ w : d.Ω, Score (L w.2)} {a b} :
    (∀ᶠ w in d.W.f, (f w).InRange a b) →
    Tendsto
      (fun w => (∫ y, max (a-y) 0 ^ 2 ∂(restricted d H x w (f w)).law) /
        rk (searchCut d H x w)) d.W.f (𝓝 0)
  upper_tail {f : ∀ w : d.Ω, Score (L w.2)} {a b} :
    (∀ᶠ w in d.W.f, (f w).InRange a b) →
    (∀ᶠ w in d.W.f, Split (f w)) →
    Tendsto
      (fun w => (∫ y, max (y-b) 0 ^ 2 ∂(restricted d H x w (f w)).law) /
        rk (searchCut d H x w)) d.W.f (𝓝 0)
  arrival {S₀ : Type} [CompleteLattice S₀] [Ranked S₀] [CutOK S₀] {t}
      (dest : RankLimit d.W (Harbor d H x) t S₀) :
    0 < den S₀ → Arrival d H x dest
  reception {L₀ S₀ : Type} [CompleteLattice L₀] [Ranked L₀] [CutOK L₀]
      [CompleteLattice S₀] [Ranked S₀] [CutOK S₀] {s t}
      (orig : RankLimit d.U L s L₀)
      (dest : RankLimit d.W (Harbor d H x) t S₀) :
    den L₀ = den S₀ → 0 < den L₀ → Reception d H h x orig dest

end OAI.NumberTheory.Langlands.Search

namespace OAI.NumberTheory.Langlands.Search

/-- Upper search theorem interface. -/
class UpperResults : Prop where
  search {I : Type} (d : Setup I)
      {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
      {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)]
      [∀ w, CutOK (S w)]
      (H : ∀ w : d.Ω, Score (L w.2) → Score (S w))
      (h : ∀ w, S w → EReal)
      (x : ∀ w : d.Ω, Tray d.g (d.n w.2) (L w.2)) :
    UpperInput d H h x → SearchOutput d H h x

end OAI.NumberTheory.Langlands.Search
