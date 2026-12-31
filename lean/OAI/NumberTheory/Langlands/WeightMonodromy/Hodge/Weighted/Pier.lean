module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.LibraryFile
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Whirl.Swirl
public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.GField.Restrict

/-!
# Incidence needed to redeem a receipt

This isolates the interface to the sparse incidence construction from
the row system and carry properties.

For all coarse targets there is a low layout with slots labelled by
absolute Galois elements over the target. We can get a high layout too
(with all translates), at any band and negligible trimming. There are nets
between low and translated high layouts labelled compatibly with Frobenius
outside the trimmed primes.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Sight Whirl

/-- The label of an absolute element matches an arithmetic Frobenius. -/
def Match (K : GField) (a : AbsGal ℚ) (q : Nat.Primes) : Prop :=
  (FinPlace.ratEquiv.symm q).Unram K ∧
  ∃ w : FinPlace K, w.p = q ∧ K.proj a = w.arFrob ℚ

variable {p : ℕ} [Fact p.Prime]

def sail (K : GField) (g : Gp p) : K.G := K.proj ((localPlace p).galMap g)

variable [EN.Env]

structure Pier (p : ℕ) [Fact p.Prime] (Ω : Type) [Finite Ω] [Nonempty Ω]
    (rate : ℝ) (K₀ K : GField) (ε : ℝ) where
  cabinet : Cabinet Ω p rate
  S : GradeSys.{0}
  H : ℝ
  lens : Lens cabinet.sys S K.G H
  jensen : lens.Jensen (sail K) cabinet.bank
  panel (w : PosReal) : Panel.Normal Ω rate
  sparse (w) : (panel w).panel.Sparse
  view (w) : View (panel w).panel cabinet.signals lens w (panel w).X
  W : PosReal
  ge : 1 ≤ W.val
  lows : K₀.G → Type
  [finite (x) : Finite (lows x)]
  [ne (x) : Nonempty (lows x)]
  low (x) : Layout (panel W).X (lows x)
  defect (x) : (low x).defect (len (panel W).C) ≤ ε
  label (x) : lows x → AbsGal ℚ
  coarse (x j) : K₀.proj (label x j) = x

attribute [instance] Pier.finite Pier.ne

namespace Pier

variable {Ω : Type} [Finite Ω] [Nonempty Ω] {rate : ℝ} {K₀ K : GField} {ε : ℝ}
  (R : Pier p Ω rate K₀ K ε)

/-- High layouts at the band indexed by z; target a, requirement P. -/
structure Wings (L : ℝ) (m z : ℕ) (a : K₀.G) (P : Nat.Primes → Prop) where
  batch : Shares.{0}
  total : batch.total = 1
  label : batch → AbsGal ℚ
  coarse (j) : K₀.proj (label j) = a
  line : Line K.G R.H batch
  ordered (j) : Ordered p m z (line.mark j).order
  left (j) : -y p z - L ≤ (line.mark j).left
  high (g : Gp p) (w) : Layout (R.panel w).X batch
  lane (g w) : (R.view w).Lane (line.shift 0 (sail K g)) (high g w)
  defect (g w) : tiny p z ≤ (w : PosReal).val →
    (high g w).defect (len (R.panel w).C) ≤ ε
  net (x g) : Net (R.low x) (high g R.W) ε fun i j =>
    ∃ q, P q ∧ Match K ((localPlace p).galMap g * label j * (R.label x i)⁻¹) q

/-- Availability in a range of bands. -/
structure Open (L D δ : ℝ) (m : ℕ) : Prop where
  group : Nat.card K.G ≤ p ^ (m ^ 3)
  permit : Permit p L m m
  wings {z : ℕ} : z ≤ m → m ≤ z^2 → ∀ a P,
    Trim (start p z) D δ P → Nonempty (R.Wings L m z a P)

end Pier

/-- Uniform in passive alphabet and rate. -/
def HasPier (p : ℕ) [Fact p.Prime] (K₀ K : GField) (ε L D δ : ℝ) (m : ℕ) : Prop :=
  ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
    ∃ R : Pier p Ω rate K₀ K ε, R.Open L D δ m

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
