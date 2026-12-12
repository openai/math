module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Agreement
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Recovery
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Grid
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Kernel

/-!
# The archimedean bridge inequality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

open Crossing

variable {L L' : Layout Plane X}

open GridMoves
variable [NumberField K] [Fintype X] [Nonempty X]

lemma boost (hv : v.Tight) (hk : Stable v) (hs : SharpSelection K v t)
    (hI : Complex.I ∈ K)
    {r : ℝ} (hm : Move t L L' r) {x : X → K} (hx : NonzeroIntegral x) :
    ∃ P : (K →+* ℂ) → Thermal t,
      (∀ σ f, (∀ x : K, f (x : ℂ) = σ x) → ProfileBound (P σ) v f K) ∧
      2 * frost v L' x - frost v L x + r ≤ 𝔼 σ, (P σ).log L (σ ∘ x) := by
  let S : Set ((K →+* ℂ) → Thermal t) :=
    {P | ∀ σ f, (∀ x : K, f (x : ℂ) = σ x) → ProfileBound (P σ) v f K}
  let score (P : (K →+* ℂ) → Thermal t) := 𝔼 σ, (P σ).log L (σ ∘ x)
  have ev (σ) : Continuous (fun P : (K →+* ℂ) → Thermal t => P σ) := continuous_apply _
  have comp : IsCompact S := by
    apply IsClosed.isCompact
    simp only [S,Set.ofPred_forall]
    exact isClosed_iInter (fun σ => isClosed_iInter fun f => isClosed_iInter fun _ =>
      (isClosed_profileBound t v f K).preimage (ev σ))
  have cont : Continuous score := by
    simp only [score,Fintype.expect_eq_sum_div_card]
    exact (continuous_finsetSum _ fun σ _ =>
      (Thermal.continuous_log ..).comp (ev σ)).div_const _
  have make (p : LocalFamily K v t) (h : ∀ σ, (priceAt p (some σ)).Sharp) (z : Plane) :
      ∃ P ∈ S, score P = arch p (L.map (z + ·)) x := by
    choose Q hQ agree using fun σ => materialize (h σ) (priceAt_triangle p _) hv hI
    refine ⟨fun σ => (Q σ).translate z, fun σ f h => (hQ σ f h).translate hk z, ?_⟩
    simp only [score,arch,Thermal.translate_log,agree]
  have ne : S.Nonempty := by
    obtain ⟨p,-,h⟩ := hs L x hx
    obtain ⟨P,hP,-⟩ := make p h 0
    exact ⟨P,hP⟩
  obtain ⟨P,hP,max⟩ := comp.exists_isMaxOn ne cont.continuousOn
  refine ⟨P,hP,?_⟩
  refine le_of_forall_pos_le_add fun ε he => ?_
  change _ ≤ score P + ε
  obtain ⟨Y,fy,ny,z,I,fi,b,B⟩ := weave hm (sub_lt_self r he)
  obtain ⟨p,clear,h⟩ := b.clear hv hs (sturdy_prod (fun _ : Y => hx))
  rw [frost_prod v _ (fun _ => hx.ne), frost_prod v _ (fun _ => hx.ne),
    arch_prod _ p (fun _ => hx.ne)] at clear
  have upper : ∑ y, arch p (L.map (z y + ·)) x ≤ ∑ _ : Y, score P := by
    refine Finset.sum_le_sum fun y _ => ?_
    obtain ⟨Q,hQ,e⟩ := make p h (z y)
    exact e ▸ max hQ
  simp only [frost_shift hk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    at clear upper
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card Y)
  linarith only [clear,upper,B]

theorem BridgeBound.of_estimates (relay : MixedTate.Obstruction.Relay.Principle) : BridgeBound := by
  intro K _ hI v hv hk hb X _ _ L L' t r ht hm x hn hi
  let := Fintype.ofFinite X
  have hs : SharpSelection K v t := balance hb hv hk ht (Agreement.exists_labels K relay hv ht)
  obtain ⟨P,hP,h⟩ := boost hv hk hs hI hm ⟨hn,hi⟩
  rw [Fintype.expect_eq_sum_div_card] at h
  exact ⟨P,hP,h⟩

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
