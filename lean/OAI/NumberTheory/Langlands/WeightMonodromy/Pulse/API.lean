module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.WorldRelay
public import OAI.NumberTheory.Langlands.WeightMonodromy.Shop
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Construct
public import OAI.NumberTheory.Langlands.WeightMonodromy.Prism

/-!
# The finite pressure certificate

Uniform estimate, comparing up to two measured places (`v`) with an
unramified anchor (`a`). The map is the entropy relay. All at finite
labels, fixed entropy world from the Shop API (height-exact sensors).
No thickness limits here.

This file gives **API statements**, not proofs; the proof providing
`CertificationAPI` is separate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN Filter MT

variable {P : GField} {s : Finset (FinPlace P)} {ι : Type} [Fintype ι]

/-- Slot channels at the targets and in the zoom, on the coefficient field `K`. -/
def worldChannels (D : Shop P s) (emb : ∀ b : FinPlace P, P →+* Cp b.p)
    (a : FinPlace P) (Z : Zoom (D.W.loc a)) (v : ι → FinPlace P) (w : ι → ℝ)
    (za : Jets Z.geo a.p) (ts : ∀ i, Jets (D.W.loc (v i)) (v i).p)
    (K : GField) (f : K →+* P) :
    Channels (worldRelay D.W a Z v w) K
  | none => za.slots K ((emb a).comp f)
  | some i => (ts i).slots K ((emb (v i)).comp f)

/-- Uniform certification with coefficient field `K` and maximal order `k`.
Anchors unramified in `K` (expressed via the `Uncolored` condition).
Measured targets with the same property enable requests with many labels;
one-label requests work even for ramified target primes. -/
def Certificate (C R : ℝ) (K : GField) (k : ℕ) : Prop :=
  ∀ {P : GField} {s : Finset (FinPlace P)}
    (D : Shop P s) (emb : ∀ b : FinPlace P, P →+* Cp b.p)
    (a : FinPlace P) (Z : Zoom (D.W.loc a))
    {ι : Type} [Fintype ι] (v : ι → FinPlace P) (w : ι → ℝ)
    (za : Jets Z.geo a.p) (ts : ∀ i, Jets (D.W.loc (v i)) (v i).p)
    (f : K →+* P) (ha : a ∈ s) (hv : ∀ i, v i ∈ s),
    D.Paid emb →
    (∃ D₀, Jets.Physical (makeOptic (D.input a ha)) D₀) →
    Jets.Physical (zoomOptic (D.input a ha) Z) za →
    (∀ i, Jets.Physical (makeOptic (D.input (v i) (hv i))) (ts i)) →
    Fintype.card ι ≤ 2 →
    (worldSpecs v w).Valid D.W.wt → 0 < ∑ i, w i →
    29 ≤ (a.p : ℕ) → ↑(a.p : ℕ) ≤ R → (∀ i, ↑((v i).p : ℕ) ≤ R) →
    Slots.Uncolored K ((emb a).comp f) →
    Certified C R (worldChannels D emb a Z v w za ts K f) a.p
      (∀ i, Slots.Uncolored K ((emb (v i)).comp f)) k

/-- Finite pressure certification with absolute error constants. -/
class CertificationAPI : Prop where
  eventually_certificate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ R in atTop, ∀ K, ∀ᶠ k in atTop, Certificate C R K k

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
