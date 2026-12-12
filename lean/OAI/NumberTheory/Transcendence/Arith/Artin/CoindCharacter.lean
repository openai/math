module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Coind
public import OAI.NumberTheory.Transcendence.Arith.Artin.Additive

/-!
# Induction of Artin characters

Coset sum formula (also with arbitrary representatives).
Projection formula, transitivity, etc.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G H : Type} [Field k]
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [CompactSpace H]
  (A : Artin k G) (B : Artin k H)
  (f : G →* H) (ho : IsOpenMap f) (hc : Continuous f)
  (hi : Function.Injective f)

include hi in
theorem character_coind_of_reps {ι : Type} [Fintype ι] (r : ι → H)
    (hr : Function.Bijective (fun i => (r i : H ⧸ f.range))) (h : H) :
    (A.coind f ho).character h =
      ∑ i, Function.extend f A.character 0 ((r i)⁻¹ * h * r i) := by
  rw [character_apply,
    trace_sum_of_resolution _ (fun i => A.packet f ho hi (r i))
      (fun i => A.eval f ho (r i)⁻¹) (A.sum_packet_of_reps f ho hi r hr)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : A.eval f ho (r i)⁻¹ ∘ₗ (A.coind f ho).ρ h ∘ₗ A.packet f ho hi (r i) =
      Function.extend f A.ρ 0 ((r i)⁻¹ * h * r i) := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, eval_rho, eval_packet, eval_generator]
  rw [eq]
  generalize (r i)⁻¹ * h * r i = t
  by_cases e : t ∈ f.range
  · obtain ⟨g,rfl⟩ := e
    rw [hi.extend_apply, hi.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ e, Function.extend_apply' _ _ _ e]
    simp


include hi in
theorem character_coind [Fintype (H ⧸ f.range)] (h : H) :
    (A.coind f ho).character h =
      ∑ t : H ⧸ f.range, Function.extend f A.character 0 (t.out⁻¹ * h * t.out) :=
  character_coind_of_reps _ _ _ hi _ (bijective_out f) h

/-- Induced character as linear operation (on general functions,
use the fixed representatives). -/
def induce (ho : IsOpenMap f) : (G → k) →ₗ[k] (H → k) :=
  have := finite_quotient_range f ho
  letI := Fintype.ofFinite (H ⧸ f.range)
  {
    toFun := fun x h =>
      ∑ t : H ⧸ f.range, Function.extend f x 0 (t.out⁻¹ * h * t.out)
    map_add' x y := by
      have e := Function.extend_add f x y 0 0
      rw [zero_add] at e
      funext h
      simp only [e, Pi.add_apply, Finset.sum_add_distrib]
    map_smul' c x := by
      have e := Function.extend_smul c f x 0
      rw [smul_zero] at e
      funext h
      simp only [e, Pi.smul_apply, ← Finset.smul_sum, RingHom.id_apply] }

include hi in
theorem character_coind_eq :
    (A.coind f ho).character = induce f ho A.character := by
  have := finite_quotient_range f ho
  let := Fintype.ofFinite (H ⧸ f.range)
  exact funext (character_coind _ _ _ hi)


section Compact

variable [IsTopologicalGroup G] [CompactSpace G] [CharZero k]

/-- Left reciprocity on characters does not need injectivity. -/
theorem pair_coind : (A.coind f ho).pair B = A.pair (B.comp f hc) := by
  rw [pair_comm, pair_coind_right _ _ _ _ hc, pair_comm]

include hc

theorem character_coind_congr {A A' : Artin k G}
    (e : A.character = A'.character) :
    (A.coind f ho).character = (A'.coind f ho).character := by
  rw [character_eq_iff]
  intro i
  rw [mult, mult, pair_coind_right _ _ _ _ hc, pair_coind_right _ _ _ _ hc]
  exact pair_congr_right _ e

omit [CompactSpace G] in
theorem character_prod_coind (A' : Artin k G) :
    ((A.prod A').coind f ho).character =
      (A.coind f ho).character + (A'.coind f ho).character := by
  rw [← character_prod, character_eq_iff]
  intro i
  simp only [mult, pair_prod_right, pair_coind_right _ _ _ _ hc]

theorem isAdditive_character_coind :
    IsAdditive (fun A : Artin k G => (A.coind f ho).character) where
  base := by
    rw [← character_null, character_eq_iff]
    simp [mult, pair_coind_right _ _ _ _ hc]
  congr := character_coind_congr f ho hc
  prod _ _ := character_prod_coind _ f ho hc _


theorem character_dual_coind :
    (A.dual.coind f ho).character = (A.coind f ho).dual.character := by
  rw [character_eq_iff]
  intro i
  rw [mult, mult, ← pair_dual_left,
    pair_coind_right _ _ _ _ hc, pair_coind_right _ _ _ _ hc, ← pair_dual_left]
  exact pair_congr_left _ (by ext; simp)

theorem character_tensor_coind :
    ((A.tensor (B.comp f hc)).coind f ho).character =
      ((A.coind f ho).tensor B).character := by
  rw [character_eq_iff]
  intro i
  rw [mult, mult, pair_comm, pair_comm i.rep,
    pair_coind _ _ _ _ hc, pair_tensor, pair_tensor, pair_coind _ _ _ _ hc]
  exact pair_congr_right _ (by ext; simp)

variable {I : Type} [Group I] [TopologicalSpace I] [IsTopologicalGroup I] [CompactSpace I]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem character_coind_trans (g : H →* I) (hgo : IsOpenMap g) (hgc : Continuous g) :
    ((A.coind f ho).coind g hgo).character =
      (A.coind (g.comp f) (hgo.comp ho)).character := by
  rw [character_eq_iff]
  intro i
  rw [mult, mult, pair_coind_right _ _ _ _ hgc, pair_coind_right _ _ _ _ hc,
    pair_coind_right _ _ _ _ (show Continuous (g.comp f) from hgc.comp hc)]
  rfl

omit hc


theorem character_coind_id :
    (A.coind (MonoidHom.id G) IsOpenMap.id).character = A.character := by
  rw [character_eq_iff]
  intro i
  rw [mult, pair_coind_right _ _ _ _ (show Continuous (MonoidHom.id G) from continuous_id)]
  rfl


include hc in
omit [IsTopologicalGroup G] [CompactSpace G] in
theorem character_coind_comp_of_surjective (h : Function.Surjective f) :
    ((B.comp f hc).coind f ho).character = B.character := by
  rw [character_eq_iff]
  intro i
  rw [mult, pair_coind_right _ _ _ _ hc, pair_comp _ _ _ _ h]
  rfl


omit [IsTopologicalGroup G] [CompactSpace G] in
include hc in
theorem character_comp_coind_of_bijective (h : Function.Bijective f) :
    ((A.coind f ho).comp f hc).character = A.character := by
  let D := A.descend f h.surjective ho (by rw [f.ker_eq_bot_iff.mpr h.injective]; exact bot_le)
  have e : D.comp f hc = A := descend_comp ..
  rw [← e]
  ext g
  rw [character_comp, character_comp, character_coind_comp_of_surjective _ _ _ _ h.surjective]

end Compact

/-- If a normal subgroup already acts trivially, so too after induction. -/
theorem le_ker_coind (N : Subgroup H) [hn : N.Normal]
    (h : N ≤ A.ρ.ker.map f) :
    N ≤ (A.coind f ho).ρ.ker := by
  intro n hx
  change (A.coind f ho).ρ _ = 1
  refine LinearMap.ext fun x => A.eval_ext f ho fun t => ?_
  obtain ⟨g,hg,e⟩ := h (hn.conj_mem n hx t)
  change A.ρ g = 1 at hg
  rw [eval_rho, show t*n = f g * t by rw [e,inv_mul_cancel_right], eval_mul,hg]
  rfl


end Artin

end OAI.NumberTheory.Transcendence
