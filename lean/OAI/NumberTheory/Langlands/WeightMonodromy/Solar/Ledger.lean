module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.HouseBudget
public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

/-!
# Thermal input from adelic prices

All places above a base place measured as one mixture (same embedding
on the base field). Tags are places above the base place.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Tensor Thread Bose MeasureTheory _root_.NumberField

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

structure Ledger (f : K →+* E) (emb : ∀ v : FinPlace K, K →+* Cp v.p) where
  H : Price Space E
  law : H.MetricLaw .trivial
  hom : H.Homogeneous
  Tag : FinPlace K → Type
  [finite : ∀ v, Fintype (Tag v)]
  [nonempty : ∀ v, Nonempty (Tag v)]
  place : (Σ v, Tag v) → FinPlace E
  inj : Function.Injective place
  sum (v) : ∑ t, (place ⟨v,t⟩).toPlace.weight = v.toPlace.weight
  g (j : Σ v, Tag v) : E →+* Cp j.1.p
  norm (j x) : ‖g j x‖ = (place j).toPlace.abv x
  extendsEmb (j x) : g j (f x) = emb j.1 x
  τ : Index → (v : FinPlace K) → Tariff (Cp v.p)
  side (i v) : (τ i v).side = 0
  scale (i v) : (τ i v).scale = i.b⁻¹
  abs (i v x) : (τ i v).abs x = ‖x‖
  μ : Index → (j : Σ v, Tag v) → ProbabilityMeasure (Price Space (Cp j.1.p))
  localLaw (i j) : Price.LawCompares (μ i j) H (g j) (τ i j.1)

  ae (i j) : ∀ᵐ p ∂(μ i j).toMeasure, p ∈ (μ i j).toMeasure.support
  budget (i) : H.Budget (fun j => (place j).toPlace) g (fun j => τ i j.1) (μ i)

attribute [instance] Ledger.finite Ledger.nonempty

class LedgerAPI : Prop where
  make {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    (f : K →+* E) (emb : ∀ v : FinPlace K, K →+* Cp v.p)
    (h : ∀ v x, ‖emb v x‖ = v.toPlace.abv x) :
    Nonempty (Ledger f emb)

lemma budget_pull {X : Type} {H : Price X E} {ι κ : Type} {L : ι → Type} [∀ j, Field (L j)]
    {v : ι → Place E} {g : ∀ j, E →+* L j} {τ : ∀ j, Tariff (L j)}
    {μ : ∀ j, ProbabilityMeasure (Price X (L j))}
    (bud : H.Budget v g τ μ) {i : κ → ι} (inj : Function.Injective i) :
    H.Budget (v ∘ i) (fun j => g (i j)) (fun j => τ (i j)) (fun j => μ (i j)) := by
  intro α _ A t ht s
  have h := bud A t ht (s.map ⟨i, inj⟩)
  rw [Finset.sum_map] at h
  exact h

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
