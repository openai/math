module

public import OAI.NumberTheory.Transcendence.Tensor.Flat.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Dual.Spec

/-!
# Auxiliary flat tensor input for EP

Assembly interface. Ordinary flat prices exist (`flat_exists`),
have spectral direct-sum additivity and agree exactly for the target.
And we have an integral separator with high multiplicity,
as in `Tensor.Dual`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open scoped Classical
open SensorTwo

/-- Auxiliary assembly node. -/
class Laws : Prop where
  flat_exists : Nonempty FlatTest
  /-- Price one (exponential units) on nonzero simple tensors,
  i.e. locally factored coefficients. -/
  one (v : FlatTest) {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    {T : X → ℂ} : T ≠ 0 → L.Pure T → v.ρ L T = 1
  /-- Spectral exponent, even stating direct sum on any disjoint
  coordinate blocks at the sites (summands can have different numbers of
  coordinates; represent them by extending by zero, which preserves price). -/
  direct (v : FlatTest) (S : Finset Plane) : 2 ≤ S.card →
    0 < width S ∧
    ∀ {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X},
      L.supp ⊆ S → ∀ {I : Type} [Fintype I] (t : I → X → ℂ),
        (∀ s ∈ S, ∀ i j x y, L.rel s x y → t i x ≠ 0 → t j y ≠ 0 → i = j) →
          v.ρ L (∑ i, t i) ^ (width S)⁻¹ = ∑ i, v.ρ L (t i) ^ (width S)⁻¹
  targetPrice (t : Target) (v : FlatTest) :
    v.ρ t.layout (fun x => t.Y x) = (2 : ℝ) ^ t.cost
  target_nn (t : Target) : 0 ≤ t.cost
  smul {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    {T : X → ℂ} {p : ℝ} : FTP L T p → ∀ c : ℂ, FTP L (c • T) p
  add (t : Target) (hw : width t.support ≤ 3)
    {T U : t.Index → ℂ} {p q : ℝ} :
    FTP t.layout T p → FTP t.layout U q → FTP t.layout (T + U) (max p q + 3)
  anyPrice (t : Target) (hw : width t.support ≤ 3)
    {B : ℝ} (hB : bits t.Index ≤ B) (T : t.Index → ℂ) :
    FTP t.layout T (t.cost + 3 * B)
  multiplicity (t : Target) (hw : width t.support ≤ 3)
    {B d g θ : ℝ} (hB : 1000 ≤ B) (hI : bits t.Index ≤ B)
    (hg : B⁻¹ ≤ g) (hg' : g ≤ 1)
    (hd : 1 ≤ d) (hd' : d ≤ 100 * B)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
    (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → t.Index) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (B^20 * n)) ∧
      Dual.splitDot f 0 t.Y t.Y ≠ 0 ∧
      ∀ a b : t.Index → qbar,
        Dual.Atom (FTP t.layout) B (t.cost - g) a →
        Dual.Atom (FTP t.layout) B (t.cost + d) b →
        Dual.PairVanishes f θ a b

lemma Target.ftp_Y [Laws] (t : Target) :
    FTP t.layout (fun x => t.Y x) t.cost :=
  fun v => (Laws.targetPrice t v).le

end OAI.NumberTheory.Transcendence.Tensor.Flat
