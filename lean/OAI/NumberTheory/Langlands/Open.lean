module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Effective
import OAI.NumberTheory.Langlands.Revenue

/-!
# Changing the offset mask on a null set

For the era identification, coupons must have offsets **interior** to
the indicated set. But one may take this set only up to a.e. equality
to describe the gift: the change of coupons does not change it.
In particular, for a non-Borel offset mask with null boundary and compact
closure one may use its interior as Jordan representative.
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter

set_option autoImplicit false

namespace Mask

variable {X L : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [Lattice L] [OrderBot L] [Ranked L] {μ : Measure X} {c : ℝ}
  {f : Jordan μ → L} (h : Split f (fun s => c * μ.real s))
  (z : rk (⊥ : L) = 0) {s t : Jordan μ}
include h z

theorem Split.ae_mono (le : (s : Set X) ≤ᵐ[μ] (t : Set X)) :
    f s ≤ f t := by
  have vanish : f (s \ t) = ⊥ := by
    refine (eq_of_le_of_rk_ge bot_le ((h.bound _).trans ?_)).symm
    simp [measureReal_def, ae_le_set.mp le, z]
  rw [← sup_sdiff_inf s t, (split_iff.mp h).2.1, vanish, bot_sup_eq]
  exact h.mono inf_le_right

theorem Split.ae_congr (e : (s : Set X) =ᵐ[μ] (t : Set X)) :
    f s = f t :=
  le_antisymm (h.ae_mono z e.le) (h.ae_mono z e.ge)

end Mask

namespace LatticeModifications

open Anchor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

local notation "X" => Offset S.n F
local notation "ν" => Offset.Haar S.n F S.b

/-- Given an offset mask `s`, one may be working with its closure to
speak of Haar integrals. Its **interior** keeps exactly the allowed
offsets for coupons. The Jordan representative thus obtained agrees
a.e. with the closure representative of `s`. Allows a coordinate change such
as inversion. -/
theorem Anchor.inner_plaque (s : Set X) (n : ν (frontier s) = 0)
    (c : IsCompact (closure s))
    (e : X ≃ₜ X) (h : MeasurePreserving e ν ν) :
    ∃ Ω : Plaque S, (Ω : Set X) = e ⁻¹' (interior s) ∧
      (Ω : Set X) =ᵐ[ν] e ⁻¹' (closure s) ∧
      ∀ p : Portico S, p.Inside Ω ↔ p.Inside (e ⁻¹' s) := by
  have j : IsJordan ν (e ⁻¹' (interior s)) := by
    refine ⟨⟨(isOpen_interior.preimage e.continuous).measurableSet, ?_⟩, ?_⟩
    · rw [← e.preimage_frontier, h.measure_preimage
          isClosed_frontier.measurableSet.nullMeasurableSet]
      exact measure_mono_null frontier_interior_subset n
    · rw [← e.preimage_closure, e.isCompact_preimage]
      exact c.of_isClosed_subset isClosed_closure (closure_mono interior_subset)
  refine ⟨⟨_,j⟩, rfl, h.quasiMeasurePreserving.preimage_ae_eq (s := interior s) ?_, ?_⟩
  · exact (interior_ae_eq_of_null_frontier n).trans
      (closure_ae_eq_of_null_frontier n).symm
  · intro p
    change p.Inside (e ⁻¹' interior s) ↔ _
    rw [e.preimage_interior]
    unfold Portico.Inside
    rw [interior_interior]

namespace Almanac.Placard

variable {B : Backdrop} [GenericKit.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape} {b : Banner l a}
  {I : Type} {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
  {P : Placard o b T s} {U : UFrame I} {μ : ℝ}

theorem Redeemed.gift_congr (h : P.Redeemed U μ)
    {Ω Ω' : Plaque S} (e : (Ω : Set X) =ᵐ[ν] (Ω' : Set X)) :
    P.gift U Ω = P.gift U Ω' :=
  h.fg.ae_congr (Tariff.space_base _) e

theorem Redeemed.giftW_congr (h : P.Redeemed U μ)
    {W} (w : Tendsto W U.f atTop)
    {Ω Ω' : Plaque S} (e : (Ω : Set X) =ᵐ[ν] (Ω' : Set X)) :
    P.giftW U W Ω = P.giftW U W Ω' :=
  (h.long _ w).ae_congr (Tariff.space_base _) e

end Almanac.Placard
end LatticeModifications
end OAI.NumberTheory.Langlands
