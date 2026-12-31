module

public import OAI.NumberTheory.Langlands.Probe.Affine.Rescale
public import OAI.NumberTheory.Langlands.Probe.Gauge
public import OAI.NumberTheory.Langlands.Probe.Meshes

/-!
# Existence and uniform effects of probe pricing (P4): statements

* `PricingAPI`: over complete coefficient price, existence of a model.
  Use `priced`, and `price` for a choice of prices, to be unique on the
  pricing domain by comparison.
* `FundingAPI`, `MeshAPI`: uniform costs table for all probe models
  over complete coefficients; and uniform mesh theorem.
* `BoxedAPI`: box pointwise cuts in integer probe.

The auxiliary classes are independent of `PricingAPI`; their statements
quantify all models.

-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open DG _root_.CategoryTheory

variable {ι : Type} (d : ι → ℕ)

/-- Evaluation family, alias with TriCat annotation for type inference. -/
abbrev tests (G : Type) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (d : ι → ℕ) (A : DGCat.{0}) [Stable A] :
    (ι → G) → (cat G d A).triCat ⥤ A.triCat :=
  eval G d A

class BoxedAPI : Prop where
  boxed {ι : Type} [Fintype ι] (d : ι → ℕ) (A : DGCat.{0}) [Stable A] :
    Boxed d (tests ℤ d A)

class PricingAPI : Prop where
  priced {ι : Type} [Fintype ι] (d : ι → ℕ) (A : DGCat.{0}) [Stable A] :
    Priced d (tests ℚ d A)

export PricingAPI (priced)

variable [Fintype ι]

section
variable [PricingAPI] {A : DGCat.{0}} [Stable A] (P : {p : Price A.triCat // p.Complete})

/-- A choice of probe prices over a complete coefficient price. -/
abbrev price : (ι → ℂ) → Price (cat ℚ d A).triCat :=
  (priced d A).price P

lemma model : Model d (tests ℚ d A) P.val (price d P) :=
  (priced d A).model P

lemma complete (z) : (price d P z).Complete := (model d P).complete z
end

/-- Funding guarantee at dimensions d. -/
def Funds (B : Gauge ι) : Prop :=
  ∀ {A : DGCat.{0}} [Stable A] {P : Price A.triCat} {V},
    Model d (tests ℚ d A) P V → P.Complete →
      ∀ z ∈ upper, Funded d B (tests ℚ d A) P (V z) z

/-- Mesh guarantee at dimensions d. -/
def Successful (B : MeshTable) : Prop :=
  ∀ {A : DGCat.{0}} [Stable A] {P : Price A.triCat} {V},
    Model d (tests ℚ d A) P V → P.Complete →
      Meshes d B (tests ℤ d A) P V ((Affine.ints ι).res d A).h

class FundingAPI : Prop where
  availability {ι : Type} [Fintype ι] (d : ι → ℕ) : ∃ B, Funds d B

class MeshAPI : Prop where
  availability {ι : Type} [Fintype ι] (d : ι → ℕ) : ∃ B, Successful d B

/-- A choice of gauge. -/
def gauge [FundingAPI] : Gauge ι := (FundingAPI.availability d).choose

lemma funds [FundingAPI] : Funds d (gauge d) := (FundingAPI.availability d).choose_spec

/-- A choice of mesh table. -/
def table [MeshAPI] : MeshTable := (MeshAPI.availability d).choose

lemma successful [MeshAPI] : Successful d (table d) := (MeshAPI.availability d).choose_spec

variable [PricingAPI] {A : DGCat.{0}} [Stable A] (P : {p : Price A.triCat // p.Complete})

lemma funded [FundingAPI] {z} (hz : z ∈ upper) :
    Funded d (gauge d) (tests ℚ d A) P.val (price d P z) z :=
  funds d (model d P) P.property z hz

lemma meshes [MeshAPI] :
    Meshes d (table d) (tests ℤ d A) P.val (price d P) ((Affine.ints ι).res d A).h :=
  successful d (model d P) P.property

end OAI.NumberTheory.Langlands.Probe
