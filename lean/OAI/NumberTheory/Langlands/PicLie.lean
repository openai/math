module

public import OAI.NumberTheory.Langlands.PicardQuotient
public import OAI.NumberTheory.Langlands.IsLie.NSSExtension
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# No small subgroups on the Picard quotient
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

open Langlands

variable {K : Type} [Field K] [NumberField K]

open Set

theorem discreteTopology_group_countable (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [BaireSpace G] [Countable G] : DiscreteTopology G := by
  obtain ⟨x, y, h⟩ := nonempty_interior_of_iUnion_of_closed (f := fun x : G => {x})
    (fun _ => isClosed_singleton) (by ext; simp)
  obtain rfl := mem_singleton_iff.mp (interior_subset h)
  apply discreteTopology_of_isOpen_singleton_one
  have : IsOpen ({y} : Set G) :=
    isOpen_iff_mem_nhds.mpr (by rintro _ rfl; exact mem_interior_iff_mem_nhds.mp h)
  convert this.preimage ((continuous_const (y := y)).mul (continuous_id' (X := G))) using 1
  ext z
  simp

theorem IsLie.codomain_of_countable_ker {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [Group H] [TopologicalSpace H] [T2Space H] [IsLie G] (f : G →ₜ* H)
    (ho : IsOpenMap f) (hc : (f.ker : Set G).Countable) : IsLie H := by
  have : Countable f.ker := hc.to_subtype
  have : LocallyCompactSpace f.ker :=
    (isClosed_singleton.preimage f.continuous).locallyCompactSpace
  have : DiscreteTopology f.ker := discreteTopology_group_countable _
  have h : {(1 : f.ker)} ∈ 𝓝 (1 : f.ker) := (isOpen_discrete _).mem_nhds (by rfl)
  rw [nhds_subtype] at h
  obtain ⟨V, hV, h⟩ := h
  have : (fun p : G × G => p.1 / p.2) ⁻¹' V ∈ 𝓝 (1, 1) :=
    (continuous_fst.div' continuous_snd).continuousAt.preimage_mem_nhds (by simpa using hV)
  rw [nhds_prod_eq] at this
  obtain ⟨U, hU, W, hW, h'⟩ := mem_prod_iff.mp this
  refine IsLie.codomain_of_open_injOn f.toMonoidHom ho (inter_mem hU hW) ?_
  intro x hx y hy he
  let z : f.ker := ⟨x / y, by rw [MonoidHom.mem_ker, map_div, div_eq_one]; exact he⟩
  have : z = 1 := h (h' (a := (x, y)) ⟨hx.1, hy.2⟩)
  exact div_eq_one.mp (congrArg Subtype.val this)

-- Elementary shortcut avoiding imports from larger Lie-group theory.
theorem isLie_units_field (F : Type*) [NontriviallyNormedField F] [NormedAlgebra ℝ F] : IsLie Fˣ := by
  refine ⟨{x | ‖x.val - 1‖ < 1 / 2}, (isOpen_lt
    (Units.continuous_val.sub continuous_const).norm continuous_const).mem_nhds (by simp), ?_⟩
  intro H h
  suffices hall : ∀ n : ℕ, ∀ x : Fˣ, x ∈ H → ‖x.val - 1‖ ≤ (2/3 : ℝ)^n by
    refine H.eq_bot_iff_forall.mpr (fun x hx => Units.ext (sub_eq_zero.mp ?_))
    apply norm_le_zero_iff.mp
    exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun n => hall n x hx)
  intro n
  induction n with
  | zero => exact fun x hx => ((show ‖x.val - 1‖ < 1 / 2 from h hx).trans (by norm_num)).le
  | succ n ih =>
    intro x hx
    have H1 := ih _ (pow_mem hx 2)
    rw [Units.val_pow_eq_pow_val, show x.val^2 - 1 = (x.val + 1) * (x.val - 1) by ring,
      norm_mul] at H1
    have H2 : ‖x.val - 1‖ < 1 / 2 := h hx
    have H3 := norm_sub_le (x.val + 1) (x.val - 1)
    rw [show x.val + 1 - (x.val - 1) = (2 : ℝ) • (1 : F) by rw [two_smul]; ring,
      norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)] at H3
    have H4 : 3 / 2 ≤ ‖x.val + 1‖ := by linarith
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right H4 (norm_nonneg (x.val - 1))]

variable (K)

theorem isLie_archIdele : IsLie (ArchIdele K) := by
  have : ∀ v : InfinitePlace K, IsLie v.Compˣ := fun _ => isLie_units_field _
  infer_instance

namespace PicZero

instance : IsCompactLie (PicZero K) := by
  have := isLie_archIdele K
  have := IsLie.codomain_of_countable_ker _ (isOpenMap_jointArch K) (countable_jointArch_ker K)
  have : IsLie (PicZero K) := IsLie.of_injective
    (MonoidHom.inr (Multiplicative ℝ) (PicZero K)) (continuous_const.prodMk continuous_id)
    (fun _ _ h => congrArg Prod.snd h)
  exact {}

end PicZero

end OAI.NumberTheory.Langlands
