module

public import OAI.NumberTheory.Langlands.SmRep.CoinvBasic
public import OAI.NumberTheory.Langlands.SmRep.TwistBasic
public import OAI.NumberTheory.Langlands.SmRep.Avg
public import OAI.NumberTheory.Langlands.SmRep.ExactOp

/-!
# Exactness for ind-compact groups
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {U : Type} [Group U] [TopologicalSpace U]
variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
variable {π σ τ : SmRep G} {i : U →ₜ* G} {χ : U →ₜ* ℂˣ} {f : H →ₜ* G}

variable (U) in
/-- Each finite set is contained in a compact subgroup. -/
def IndCompact : Prop :=
  ∀ S : Set U, S.Finite → ∃ K : Subgroup U, S ⊆ K ∧ IsCompact (K : Set U)

namespace IsCoinv

variable {p : π →ₗ[ℂ] V}

/-- A single zero equation in the coinvariants is already witnessed by a
finite set of relations. -/
lemma finite_witness (h : π.IsCoinv i χ p) {x : π} (hx : p x = 0) :
    ∃ S : Set U, S.Finite ∧
      ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (q : π →ₗ[ℂ] W),
        (∀ u ∈ S, ∀ y, q (π.ρ (i u) y) = (χ u : ℂ) • q y) → q x = 0 := by
  have hh := h.mem_span hx
  clear hx
  induction hh using Submodule.span_induction with
  | zero => exact ⟨∅,Set.finite_empty, fun q _ => map_zero q⟩
  | mem x hx =>
    obtain ⟨u,y,rfl⟩ := hx
    exact ⟨{u}, Set.finite_singleton _, fun q hq => by
      rw [map_sub, map_smul, hq u rfl, sub_self]⟩
  | add x y _ _ ix iy =>
    obtain ⟨S,hS,iq⟩ := ix
    obtain ⟨T,hT,jq⟩ := iy
    exact ⟨S ∪ T,hS.union hT,fun q hq => by
      rw [map_add, iq q (fun u hu => hq u (.inl hu)), jq q (fun u hu => hq u (.inr hu)),
        zero_add]⟩
  | smul _ _ _ ih =>
    obtain ⟨S,hS,iq⟩ := ih
    exact ⟨S,hS,fun q hq => by rw [map_smul, iq q hq, smul_zero]⟩

end IsCoinv

variable [IsTopologicalGroup U] [T2Space U] [LocallyCompactSpace U] [TotallyDisconnectedSpace U]
variable {K : Subgroup U}

namespace IsCoinv

variable {p : π →ₗ[ℂ] V}

lemma apply_twist_avg (h : π.IsCoinv i χ p) (hK : IsCompact (K : Set U)) (x : π) :
    p (((π.pull i).twist χ⁻¹).avg K x) = p x := by
  refine test_avg ((π.pull i).twist χ⁻¹) hK p x ?_
  intro k _
  rw [twist_ρ,pull_ρ,map_smul,h.apply_ρ]
  rw [show χ⁻¹ k = (χ k)⁻¹ from rfl, Units.val_inv_eq_inv_val]
  exact inv_smul_smul₀ (χ k).ne_zero _

lemma twist_avg_zero_of_le (h : π.IsCoinv i χ p) {x : π} (hx : p x = 0) :
    ∃ S : Set U, S.Finite ∧ ∀ K : Subgroup U, S ⊆ K → IsCompact (K : Set U) →
      ((π.pull i).twist χ⁻¹).avg K x = 0 := by
  obtain ⟨S,hS,hs⟩ := h.finite_witness hx
  refine ⟨S,hS,fun K le hK => hs _ ?_⟩
  intro u hu y
  rw [← avg_ρ ((π.pull i).twist χ⁻¹) hK (le hu) y,twist_ρ,pull_ρ,map_smul]
  rw [show χ⁻¹ u = (χ u)⁻¹ from rfl, Units.val_inv_eq_inv_val]
  exact (smul_inv_smul₀ (χ u).ne_zero _).symm

lemma eq_zero_iff_twist_avg (h : π.IsCoinv i χ p) (hu : IndCompact U) (x : π) :
    p x = 0 ↔ ∃ K : Subgroup U, IsCompact (K : Set U) ∧ ((π.pull i).twist χ⁻¹).avg K x = 0 := by
  constructor
  · intro hx
    obtain ⟨S,hS,hs⟩ := h.twist_avg_zero_of_le hx
    obtain ⟨K,le,hK⟩ := hu S hS
    exact ⟨K,hK,hs K le hK⟩
  · rintro ⟨K,hK,hx⟩
    rw [← h.apply_twist_avg hK x, hx, map_zero]

section
omit [T2Space U] [LocallyCompactSpace U] [TotallyDisconnectedSpace U]

lemma apply_avg (h : π.IsCoinv i 1 p) (hK : IsCompact (K : Set U)) (x : π) :
    p ((π.pull i).avg K x) = p x :=
  test_avg (π.pull i) hK p x (fun k _ => (h.apply_ρ k x).trans (one_smul ℂ _))

lemma avg_zero_of_le (h : π.IsCoinv i 1 p) {x : π} (hx : p x = 0) :
    ∃ S : Set U, S.Finite ∧ ∀ K : Subgroup U, S ⊆ K → IsCompact (K : Set U) →
      (π.pull i).avg K x = 0 := by
  obtain ⟨S,hS,hs⟩ := h.finite_witness hx
  exact ⟨S,hS,fun K le hK => hs _ (fun _ huv y =>
    ((π.pull i).avg_ρ hK (le huv) y).trans (one_smul ℂ _).symm)⟩

end
end IsCoinv

lemma Hom.coinv_injective (hn : Normalizes i χ f) (hu : IndCompact U)
    {T : π.Hom σ} (h : Function.Injective T) :
    Function.Injective (T.coinv i χ f) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨y,rfl⟩ := π.coinvProj_surjective i χ f x
  rw [coinv_apply]
  intro hx
  obtain ⟨K,hK,hy⟩ := ((σ.coinv_isCoinv hn).eq_zero_iff_twist_avg hu _).mp hx
  refine ((π.coinv_isCoinv hn).eq_zero_iff_twist_avg hu _).mpr ⟨K,hK,h ?_⟩
  rw [map_zero]
  exact (((T.pull i).twist χ⁻¹).map_avg hK y).trans hy

lemma SES.coinv {a : π.Hom σ} {b : σ.Hom τ} (h : SES a b)
    (hn : Normalizes i χ f) (hu : IndCompact U) :
    SES (a.coinv i χ f) (b.coinv i χ f) :=
  ⟨Hom.coinv_injective hn hu h.injective, h.coinv_exact i χ f,
    Hom.coinv_surjective _ _ _ h.surjective⟩

lemma exactOp_coinv (hn : Normalizes i χ f) (hu : IndCompact U) :
    ExactOp (fun π => π.coinv i χ f) where
  zero {π} h := by
    let : Subsingleton (π.pull f) := h
    exact (π.coinvProj_surjective i χ f).subsingleton
  ses h := .inl (h.coinv hn hu).extension

end OAI.NumberTheory.Langlands.SmRep
