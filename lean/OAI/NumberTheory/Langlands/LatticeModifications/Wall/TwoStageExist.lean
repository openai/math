module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage

/-! # Constructing a `TwoStage` -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter IsLocalRing
open scoped Ultra

variable {I : Type} {G : Ground} {F : FieldOver G} {U : UFrame I}

/-- We have to exhibit only the coarse ring. -/
private lemma of_coarse
    (W : Type) [CommRing W] [Algebra G.k W] (hW : VClosed W)
    (g : W →ₐ[G.k] U.H F.K) (hg : Function.Injective g)
    (hr : ∀ a, a ∈ Set.range g ↔ F.soft U a)
    (hf : ∀ w, ¬IsUnit w ↔ F.faint U (g w)) :
    Nonempty (TwoStage F U) := by
  have := hW.isLocal
  let s : W →ₐ[G.k] ResidueField W := IsScalarTower.toAlgHom _ _ _
  let c := (AlgEquiv.ofInjective g hg).symm.toAlgHom.comp
    ((F.vIn U).codRestrict g.range fun x => (hr _).mpr (FieldOver.vIn_integral x).soft)
  let r := s.comp c
  exact ⟨{
    W := W
    κ := ResidueField W
    O := r.range
    w_vClosed := hW
    generic := g
    gen_inj := hg
    gen_mem := hr
    spec := s
    spec_surj := residue_surjective
    spec_local := ⟨fun x h => (isUnit_map_iff (residue W) x).mp h⟩
    spec_zero w := (residue_eq_zero_iff w).trans (hf w)
    coarsen := c
    coarsen_eq x := congrArg Subtype.val ((AlgEquiv.ofInjective g hg).apply_symm_apply
      ⟨F.vIn U x, (hr _).mpr (FieldOver.vIn_integral x).soft⟩)
    frac := r.range.val
    frac_inj := Subtype.val_injective
    reduce := r.rangeRestrict
    reduce_eq _ := rfl
    reduce_surj := r.rangeRestrict_surjective }⟩

namespace FieldOver

private def sub (F : FieldOver G) (U : UFrame I) : Subalgebra G.k (U.H F.K) where
  carrier := {x | F.soft U x}
  add_mem' := by
    intro a b ha hb c hc
    specialize ha c hc
    specialize hb c hc
    ultra [ha, hb] with i ha hb
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
  mul_mem' := by
    intro a b ha hb c hc
    have hc' : 1 < √c := by simpa using (Real.sqrt_lt_sqrt zero_le_one hc)
    specialize ha _ hc'
    specialize hb _ hc'
    ultra [ha, hb] with i ha hb
    rw [norm_mul]
    exact (mul_le_mul ha hb (norm_nonneg _) (Real.sqrt_nonneg c)).trans
      (Real.mul_self_sqrt (by exact zero_le_one.trans hc.le)).le
  algebraMap_mem' a := by
    apply integral.soft
    change F.integral U (U.std (algebraMap G.k F.K a))
    ultra with i
    exact F.norm_constant_le a

private lemma nonunit (a : F.sub U) : ¬IsUnit a ↔ F.faint U a := by
  constructor
  · intro h
    by_contra hf
    have h₀ : a.1 ≠ 0 := by
      rintro h₀
      exact hf (by
        rw [h₀]; refine ⟨0, zero_lt_one, ?_⟩; ultra with i; rw [norm_zero])
    have hm : F.soft U a.1⁻¹ := by
      intro c hc
      have : ¬U.Pred (fun _ x => ‖x‖ ≤ c⁻¹) a.1 :=
        fun hv => hf ⟨_, inv_lt_one_of_one_lt₀ hc, hv⟩
      ultra [this] with i hi
      rw [norm_inv]
      exact ((inv_lt_comm₀ ((inv_pos.mpr (zero_lt_one.trans hc)).trans
        (not_le.mp hi)) (zero_lt_one.trans hc)).mpr (not_le.mp hi)).le
    exact h (isUnit_iff_exists_inv.mpr ⟨⟨_, hm⟩, Subtype.ext (mul_inv_cancel₀ h₀)⟩)
  · rintro ⟨c, hc, hv⟩ ha
    obtain ⟨b, hab⟩ := ha.exists_right_inv
    obtain ⟨d, hd, h1⟩ := exists_between (max_lt hc zero_lt_one)
    have hd' := max_lt_iff.mp hd
    have hm := b.2 d⁻¹ (one_lt_inv₀ hd'.2 |>.mpr h1)
    have he : a.1 * b.1 = 1 := congrArg Subtype.val hab
    ultra at he
    ultra at hv
    ultra at hm
    obtain ⟨i, he, hx, hy⟩ := (he.and (hv.and hm)).exists
    apply_fun norm at he
    rw [norm_mul, norm_one] at he
    suffices 1 < (1 : ℝ) from lt_irrefl _ this
    calc
      _ = _ := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ < d * d⁻¹ := mul_lt_mul_of_pos_right (hx.trans_lt hd'.1) (inv_pos.mpr hd'.2)
      _ = 1 := mul_inv_cancel₀ hd'.2.ne'

end FieldOver

open FieldOver in
theorem TwoStage.nonempty (F : FieldOver G) (U : UFrame I) : Nonempty (TwoStage F U) := by
  let S : ValuationSubring (U.H F.K) := {
    __ := (F.sub U).toSubring
    mem_or_inv_mem' x := (integral_or_inv x).imp integral.soft integral.soft }
  have hS : VClosed S := VClosed.of_frac (U.H F.K)
  refine of_coarse ↥(F.sub U) hS (F.sub U).val Subtype.val_injective (fun a => ?_) nonunit
  exact ⟨by rintro ⟨x, rfl⟩; exact x.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
