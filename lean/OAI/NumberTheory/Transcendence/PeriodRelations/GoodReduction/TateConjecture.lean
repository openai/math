module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Cohomology
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusModels
public import OAI.NumberTheory.Transcendence.PeriodRelations.GoodReduction.Local
public import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
public import Mathlib.LinearAlgebra.Semisimple

/-!
# Abelian varieties over finite fields: Tate, semisimplicity

Classical inputs to P7:
* `AvCoh`: generation in H¹, additivity;
* `AvWeil`: semisimplicity and Weil numbers;
* `Tate`: Tate homomorphism theorem for reductions.

We state the last two at coefficient field ℂ (e.g. ℓ-adic or crystalline
with scalars extended via a chosen embedding).

`IsFrob p n` from EffectivePlaces means a Frobenius power, i.e. induced by
absolute p^n power morphism in a suitable finite field model.
Even model/Frobenius of the underlying variety is fine.
The "after high power" direction of Tate's theorem needed in P7 is the
inclusion of the entire intertwining space in the span of actual
homomorphisms, valid *without* taking a power. (The easy converse after
high power is by functoriality of Frobenius on a common finite field
of definition.)

Here we only use that `H` is a Weil cohomology theory with a positivity
property asking for certain degrees against hyperplane classes to be
positive integers.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.GoodReduction

open CycleClass EffectivePlaces

universe u

section Positive

variable {k E : Type} [Field k] [Field E]

def hyper (H : Coh.{u} k E) (c : H.C1)
    {X : SchFT k} {ι : Type} (f : X.X ⟶ PSpace ι) : H.Total X :=
  H.incl X 2 (c X (f.lineMap (PSpace.O1 ι)))

/-- Positivity inputs. -/
structure PositiveTheory (H : Coh.{u} k E) (c : H.C1) (cl : H.Cl) (tr : H.Trace)
    : Prop extends H.Theory c cl tr where
  hyper_pow {X : SchFT k} (hx : SP X) [ConnectedSpace X.X]
    {d : ℕ} [SmoothOfRelativeDimension d X.π]
    {ι : Type} [Finite ι] (i : X.X ⟶ PSpace ι)
    [IsClosedImmersion (prod.lift X.π i)] :
    tr X (hyper H c i ^ d) ≠ 0
  hyper_mix {X : SchFT k} (hx : SP X) [ConnectedSpace X.X]
    {d : ℕ} [SmoothOfRelativeDimension d X.π]
    {ι κ : Type} [Finite ι] [Finite κ] (i : X.X ⟶ PSpace ι)
    [IsClosedImmersion (prod.lift X.π i)]
    (f : X.X ⟶ PSpace κ) (hf : ¬∃ g : Sp k ⟶ PSpace κ, f = X.π ≫ g) :
    ∃ n : ℕ, 0 < n ∧ tr X (hyper H c f * hyper H c i ^ (d-1)) = n

def Positive (H : Coh.{u} k E) : Prop := ∃ c cl tr, PositiveTheory H c cl tr

end Positive

/-- Cohomology of abelian varieties. -/
structure CohResult {k E : Type} [Field k] [Field E]
    (H : Coh.{u} k E) (A : AGp (Sp k)) : Prop where
  gen (i : ℕ) : LinearMap.range (H.incl A.alg i) = LinearMap.range (H.incl A.alg 1) ^ i
  rank {d : ℕ} [SmoothOfRelativeDimension d A.alg.π] :
    Module.finrank E (H.g A.alg 1) = 2*d
  add {B : AGp (Sp k)} (hB : B.AbVar) (f g : B ⟶ A) :
    H.pull (f + g).alg 1 = H.pull f.alg 1 + H.pull g.alg 1

def AvCoh : Prop :=
  ∀ {k E : Type} [Field k] [IsAlgClosed k] [Field E] [CharZero E] (H : Coh.{u} k E),
    Positive H → ∀ {A : AGp (Sp k)}, A.AbVar → CohResult H A

variable {p : ℕ} [Fact p.Prime]

def AvWeil : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (H : Coh.{u} (FF p) ℂ), Positive H →
    ∀ {A : AGp (Sp (FF p))}, A.AbVar →
    ∀ {n : ℕ}, 0 < n → ∀ {f : A.alg ⟶ A.alg}, IsFrob p n f →
      Module.End.IsSemisimple (H.pull f 1) ∧
      ∀ α : ℂ, Module.End.HasEigenvalue (H.pull f 1) α →
        IsIntegral ℤ α ∧ ∀ σ : ℂ →+* ℂ, ‖σ α‖^2 = (p : ℝ)^n

/-- Lifts to a projective abelian scheme over the valuation ring. -/
def Lifts (A : AGp (Sp (FF p))) : Prop :=
  ∃ M : AGp (Sp (O p)), M.AbVar ∧ Nonempty (AGp.Cart (closed p) A M)

def Tate : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (H : Coh.{u} (FF p) ℂ), Positive H →
    ∀ {A B : AGp (Sp (FF p))}, Lifts A → Lifts B →
    ∀ {n : ℕ}, 0 < n → ∀ {f : A.alg ⟶ A.alg} {g : B.alg ⟶ B.alg},
      IsFrob p n f → IsFrob p n g →
      ∀ t : H.g B.alg 1 →ₗ[ℂ] H.g A.alg 1,
        H.pull f 1 ∘ₗ t = t ∘ₗ H.pull g 1 →
        t ∈ Submodule.span ℂ (Set.range (fun u : A ⟶ B => H.pull u.alg 1))

variable {A B : AGp (Sp (FF p))}

lemma Lifts.ab (h : Lifts A) : A.AbVar := by
  obtain ⟨_,hm,⟨a⟩⟩ := h
  exact hm.of_cart a

lemma Lifts.iso (h : Lifts A) (e : A ≅ B) : Lifts B := by
  obtain ⟨_,hm,⟨a⟩⟩ := h
  exact ⟨_, hm, ⟨((AGp.Cart.ofIso e.symm).comp a).cast (Category.id_comp _)⟩⟩

lemma Lifts.prod (hA : Lifts A) (hB : Lifts B) : Lifts (A.prod B) := by
  obtain ⟨_,hm,⟨a⟩⟩ := hA
  obtain ⟨_,hn,⟨b⟩⟩ := hB
  exact ⟨_, hm.prod hn, ⟨a.prod b⟩⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.GoodReduction
