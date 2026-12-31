module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.NumberTheory.Langlands.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
public import OAI.CategoryTheory.Langlands.Reduction

/-!
# Moving the archimedean offset

Offset packing and covering on string pairs in compact tiers.
This is used e.g. for filling out passive chips.
P4 `force:units`, archimedean meshes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open FieldSetup ArchGrid Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

namespace Vox

variable {q : l.Quake} {s : Bool}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {C : Ac.{0}}
  [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

/-- Offset volume bounds for one scanner. Pulling along workers is ok. -/
structure Flap (D : Vox R p C) (Q : Gears) (x : Chip) (m : Micro)
    (ℓ ε : ℝ) (ω : Finset (Offset S.n F))
    (y : q.Site s) (t : S.clock.Color) (a : ℝ) : Prop where
  cover (bits : TrimBits) (_ : bits.scan) :
    ∃ v, rk v ≤ (1+ε) * factor Q x m ℓ * bits.quota m a ∧
      ∀ g ∈ (S.chartAt x.style).cube ℓ, gap (D.chip x bits ((y.offset g).songs t m) a) v ≤
        ε * bits.quota m a
  chip (bits : TrimBits) (_ : bits.scan) {H : ℝ} (hH : 0 < H) :
    (1-ε) * factor Q x m ℓ * bits.quota m a * H ≤
      rk (ω.sup fun g => genRed H (D.chip x bits ((y.offset g).songs t m) a))
  scanner {H : ℝ} (hH : 0 < H) :
    (1-ε) * factor Q x m ℓ * m.leafTail a * H ≤
      rk (ω.sup fun g => genRed H (D.leaf x ((y.offset g).songs t m none) a))

end Vox

namespace Fleet

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} (f : Fleet R p)

/-- Uniform offset bounds. -/
def Flaps (l : S.Scope p) : Prop :=
  let Q := f.gears S.chassis
  ∀ x : Chip, ∀ ε > (0 : ℝ),
  ∃ k > (0 : ℝ), ∀ (n : ℕ) (B : ℝ),
  ∀ᶠ m in comap Micro.M atTop, ∀ ℓ, Wide x m ℓ →
  ∃ ω : Finset (Offset S.n F),
    (∀ g ∈ ω, g ∈ (S.chartAt x.style).cube ℓ) ∧ ω.card ≤ k * factor Q x m ℓ ∧
    ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] (D : Vox R p C), f.has D →
    ∀ {q : l.Quake} (y : q.Pair), y.Tier n →
    ∀ s, ∀ t ∈ closure {t | Ordered p q.shape s t}, ‖t‖ ≤ B →
    ∀ a, |a| ≤ B → D.Flap Q x m ℓ ε ω (y.site s) t a

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications
