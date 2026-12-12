module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Light
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Word

/-!
# Linear digit readings

*Arithmetic estimates* Cor H.5. Statements. Credits manuscripts and project.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Box

open Filter _root_.Topology Real
open scoped Alphabet

/-- Read in linear coordinates. `b` are just the wires touched, not
necessarily all wires on the alphabet. Linearity condition is additive
surjectivity, satisfied in particular by projection in any basis.
-/
def scan [Digit] {X I : Type} {b l h : DigitBand I} (p : b.Parts l h)
    (s : X → Labels b) (x : X) : Labels h :=
  (p.split (s x)).2

/-- The two physical measurements compared to classical entropy.
E and E' are conditional entropies. u, v squared distances.
d is an upper bound on the total number of wires read in f and g.
-/
structure Exposure (d : ℕ) (k w w' E E' u v : ℝ) : Prop where
  lower : (E + E') / log k ≤ u
  middle : u ≤ v
  upper : v ≤ (√((E + E') / log k) + 2 * √((2 * d * log 2) / log k)) ^ 2
  rates : 0 ≤ E ∧ E ≤ w ∧ 0 ≤ E' ∧ E' ≤ w'
  balance : E - w = E' - w'

class Snapshots : Prop extends OperatorBounds, NegligiblePermutation where
  fair [Digit] {X I : Type} [Alphabet X] [AddCommGroup X] [Finite I]
    {b l h : DigitBand I} (p : b.Parts l h) (s : X →+ Labels b) (hs : Function.Surjective s) :
    Bins.Fair (scan p s)
  measure [Digit] {X I J : Type} [Alphabet X] [AddCommGroup X] [Finite I] [Finite J]
    {b l h : DigitBand I} (p : b.Parts l h) (s : X →+ Labels b) (hs : Function.Surjective s)
    {b' l' h' : DigitBand J} (p' : b'.Parts l' h') (s' : X →+ Labels b') (hs' : Function.Surjective s')
    {d : ℕ} (hd : Nat.card I + Nat.card J ≤ d)
    (F : ThermalInput) [Fact (FlagTests.FlagTemplateLaws F.C)] (n : ℕ) {T : ℝ} (hk : 1 < F.k) (hT : 0 < T) :
    let f := scan p s
    let g := scan p' s'
    let a := F.flashStat n f 0 T
    let b₂ := F.flashStat n g 0 T
    Exposure d F.k (width (Labels h)) (width (Labels h'))
      ((unif X).CE f g) ((unif X).CE g f)
      ((tangent (hallO F.C (F.page n X)) a b₂ / uSig F.k n T) ^ 2)
      ((dist a b₂ / uSig F.k n T) ^ 2)

universe u

/-- Macroscopic conclusion (any limit of experiments). When both
readings have equal width, also records the limit as twice the first
conditional rate, as in (H2). -/
def Conclusion : Prop :=
  ∀ {ι : Type u} (U : Ultrafilter ι) (d : ℕ) {k w w' E E' u v : ι → ℝ},
    Tendsto k U atTop →
    (∃ C, ∀ᶠ i in (U : Filter ι), w i + w' i ≤ C * log (k i)) →
    (∀ᶠ i in (U : Filter ι),
      Exposure d (k i) (w i) (w' i) (E i) (E' i) (u i) (v i)) →
    ∃ a, Tendsto (fun i => (E i + E' i) / log (k i)) U (𝓝 a) ∧
      Tendsto u U (𝓝 a) ∧ Tendsto v U (𝓝 a) ∧
      ((∀ᶠ i in (U : Filter ι), w i = w' i) →
        ∃ b, Tendsto (fun i => E i / log (k i)) U (𝓝 b) ∧ a = 2 * b)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Box
