module

public import OAI.NumberTheory.Langlands.Search.Upper.Mesh
public import OAI.NumberTheory.Langlands.Search.Input
public import OAI.NumberTheory.Langlands.RankedInterval

/-!
# Profile output after saturation

The signal/reception argument only needs `Chronicle`, avoiding dependency
on all propagation proofs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper

open Filter Topology Finset

variable {I : Type} (d : Setup I)
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)]
  (H : ∀ w : d.Ω, Score (L w.2) → Score (S w))
  (b : ∀ w, S w → EReal)
  (x : ∀ w : d.Ω, Tray d.g (d.n w.2) (L w.2))

def port (z : ℝ) (w : d.Ω) : S w := (x w).region (H w) z

def track (f : ∀ i, Score (L i)) (z t : ℝ) :=
  limUnder d.W.f (fun w =>
    rk (port d H x z w ⊓ (H w (f w.2)).ge t) / (d.cfg w).mass)

variable [∀ i, CutOK (L i)] [∀ w, CutOK (S w)]

structure Conditions (z : ℝ) : Prop where
  pos : ∀ᶠ w in d.W.f, 0 < rk (port d H x z w)
  size : Tendsto (fun w => rk (port d H x z w) / (d.cfg w).mass) d.W.f (𝓝 (E z))
  track (f : ∀ i, Score (L i)) (t : ℝ) :
    Tendsto (fun w => rk (port d H x z w ⊓ (H w (f w.2)).ge t) / (d.cfg w).mass)
      d.W.f (𝓝 (Upper.track d H x f z t))
  size_exact : Tendsto (fun w => rk ((x w).exact (H w) z) / (d.cfg w).mass) d.W.f (𝓝 (E z))
  track_exact (f : ∀ i, Score (L i)) (t : ℝ) :
    Tendsto (fun w => rk ((x w).exact (H w) z ⊓ (H w (f w.2)).ge t) / (d.cfg w).mass)
      d.W.f (𝓝 (Upper.track d H x f z t))
  lower {f : ∀ w : d.Ω, Score (L w.2)} {a c} :
    (∀ᶠ w in d.W.f, (f w).InRange a c) → ∀ t < a,
      Tendsto (fun w => gap (port d H x z w) ((H w (f w)).ge t) / rk (port d H x z w))
        d.W.f (𝓝 0)
  order {f g : ∀ w : d.Ω, Score (L w.2)} {a c} :
    (∀ᶠ w in d.W.f, (f w).InRange a c ∧ (g w).InRange a c ∧ Split (f w) ∧ f w ≤ g w) →
    ∀ t u, t < u →
      Tendsto (fun w => gap (port d H x z w ⊓ (H w (f w)).ge u) ((H w (g w)).ge t) /
        rk (port d H x z w)) d.W.f (𝓝 0)
  lower_tail {f : ∀ w : d.Ω, Score (L w.2)} {a c} :
    (∀ᶠ w in d.W.f, (f w).InRange a c) →
    Tendsto (fun w =>
      (∫ y, max (a-y) 0 ^ 2 ∂((H w (f w)).slice (bot_le : ⊥ ≤ port d H x z w)).law)
      / rk (port d H x z w)) d.W.f (𝓝 0)
  upper_tail {f : ∀ w : d.Ω, Score (L w.2)} {a c} :
    (∀ᶠ w in d.W.f, (f w).InRange a c) →
    (∀ᶠ w in d.W.f, Split (f w)) →
    Tendsto (fun w =>
      (∫ y, max (y-c) 0 ^ 2 ∂((H w (f w)).slice (bot_le : ⊥ ≤ port d H x z w)).law)
      / rk (port d H x z w)) d.W.f (𝓝 0)

structure Chronicle : Prop where
  input : UpperInput d H b x
  pos : ∀ᶠ w in d.W.f, 0 < (d.cfg w).mass
  conditions (z : ℝ) : Conditions d H x z
  pass {f V} (hw : Witness d H b x f V)
      {a : ℝ} (ha : 0 ≤ a) (C : ℝ → ℝ)
      (dom : ∀ z (n : ℕ), 0 < n →
        (1/n) * ∑ j ∈ range n, track d H x f z (a+(j+1)/n) ≤ C z) :
    Pass (d.g+1) C (response V a)
  size_band :
    ∃ k : ℕ, ∀ᶠ w in d.W.f,
      rk (port d H x 0 w) / tailBase d.g (d.n w.2) ∈ Set.Icc 1 ((N (d.n w.2) : ℝ)^k)
  cost : Tendsto
    (fun w => b w (port d H x 0 w) * ↑((d.cfg w).Λ / rk (port d H x 0 w) : ℝ))
    d.W.f (𝓝 0)

end OAI.NumberTheory.Langlands.Search.Upper
