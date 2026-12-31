module

public import OAI.NumberTheory.Langlands.LatticeModifications.Swept
public import OAI.NumberTheory.Langlands.FB.FBTensor
public import OAI.NumberTheory.Langlands.TensorSb

/-!
# Blade Law

Statement predicate for an estimate in harmonic windows, in join with
a background and after applying an arbitrary fixed hardware arrow to
samples tensored with the full window of an auxiliary bundle.
-/

@[expose] public section
noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Lab BLine
open scoped Ac

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable {ι : Type} [Fintype ι]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

/-- Cost: valuation of
* dynamic background
* reduction of static cut
* window image of array of sample coupons tensored with full auxiliary.

First reduce *then* take the sup over samples.
-/
def bladeCost {σ : Type} [Fintype σ] {B Q Z : FB C} (f : Mor (B ⊗ₒ Q) Z)
    (H : ℝ) (b : Sb (win H Z)) (g : Sb (gen C Z)) (sample : σ → Sb (gen C B)) :=
  rk (b ⊔ genRed H g ⊔ ((win H).map f).push
    ((Finset.univ.sup (fun i => genRed H (sample i))).tensor (⊤ : Sb (win H Q))))

variable (D : Vox R p C) (J : ι → LeafJob h)
local notation "Ω" => Tilt p.val (Cp p.val)

/-- `y` is an actual sample that can stand in for `z`, at height H. -/
structure BladeSight (H : ℝ) (z y : Routes J p) : Prop where
  sane (i r) : (y i r).Sane
  bounded (i r) : (y i r).Bounded (J i).m.coarse
  see (i r) : (z i r).See (y i r) 1 ((J i).amp * (J i).m.long H)

/-- The one-evaluation blade law at a specified study, open region
and dynamic background. Universally quantified over other inputs. -/
def BladeAt (ε : ℝ) (S : Study Ω) (V : Set (BLine Ω)) (H : Ω → ℝ)
    (Z : FB C) (b : (v : Ω) → Sb (win (H v) Z)) : Prop :=
  S.Admissible → IsOpen V → V ⊆ S.region → HarmOn V H →
    ∀ A, 0 < A → (∀ v, pt v ∈ V → H v ∈ Set.Ioc 0 A) →
      ∀ (L : Lab K) (P : Parts L (fun i => (J i).lab R))
        (σ : Type) [Fintype σ] (Q : FB C) (f : Mor (D.wire L ⊗ₒ Q) Z)
        (g : Sb (gen C Z)) (z : Ω → σ → Routes J p),
        (∀ s, BladeOn J S V A (fun v => z v s)) →
          ∃ w, WPSHOn V w ∧
            ∀ v, pt v ∈ V →
              ∀ y : σ → Routes J p, (∀ s, BladeSight J (H v) (z v s) (y s)) →
                |w v - bladeCost f (H v) (b v) g (fun s => strum D J P (y s))| ≤
                  ε * H v * Fintype.card σ * len C (win 1 Q) * ∏ i, (J i).mass

end OAI.NumberTheory.Langlands.LatticeModifications.Rates

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open BLine Filter

variable [GenericKit.{0}] {K : LabelKit}

/-- Scope for blade laws, including allowed dynamic backgrounds. -/
structure Screen (R : RateAtlas K) (p : Nat.Primes) where
  admits {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (D : Vox R p C) (S : Study (Tilt p.val (Cp p.val)))
    (V : Set (BLine (Tilt p.val (Cp p.val)))) (H : Tilt p.val (Cp p.val) → ℝ)
    (Z : FB C) (b : (v : Tilt p.val (Cp p.val)) → Sb (win (H v) Z)) : Prop

variable {R : RateAtlas K} {p : Nat.Primes}

universe u

/-- Uniform law. -/
def Screen.Blades (r : Screen R p) : Prop :=
  ∀ {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
    {I : Type u} {U : UFrame I} {ι : I → Type} [∀ i, Fintype (ι i)]
    {J : ∀ i, ι i → LeafJob h} (_ : FastJobs U J) {ε : ℝ} (_ : 0 < ε),
    ∀ᶠ i in U.f,
      ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
        [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
        {D : Vox R p C} {S V H Z b}, r.admits D S V H Z b →
          BladeAt D (J i) ε S V H Z b

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
