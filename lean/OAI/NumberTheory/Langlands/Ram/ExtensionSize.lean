module

public import OAI.NumberTheory.Langlands.Ram.High
public import OAI.NumberTheory.Langlands.AbsGal.Abs
public import OAI.NumberTheory.Langlands.ClosureHom.Open
public import Mathlib.GroupTheory.Index
import OAI.NumberTheory.Langlands.Ram.Subgroup
import OAI.NumberTheory.Langlands.Ram.Projection
import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous

/-!
# Upper sizes as absolute upper subgroup indices
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Analysis.Langlands Langlands

open Filter
open scoped Topology


private lemma mod_card {G : Type} [Group G] (H : Subgroup G)
    {X : Type} (f : G → X) (hf : Function.Surjective f)
    (h : ∀ g g', f g = f g' ↔ g⁻¹ * g' ∈ H) :
    H.index = Nat.card X := by
  let F : G ⧸ H → X := Quotient.lift f
    (fun a b hab ↦ (h a b).mpr (QuotientGroup.leftRel_apply.mp hab))
  have hi : Function.Injective F := fun x y ↦ by
    induction x using QuotientGroup.induction_on with | _ a =>
    induction y using QuotientGroup.induction_on with | _ b =>
    exact fun e ↦ QuotientGroup.eq.mpr ((h _ _).mp e)
  have hs : Function.Surjective F := fun x ↦ by
    obtain ⟨a,rfl⟩ := hf x
    exact ⟨↑a,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩)

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

variable {K L}

section

variable [Algebra K L] [NormSMulClass K L]

lemma relIndex_upper_aux (f : L →ₐ[K] AlgClosure K) (H : Subgroup (AbsGal K))
    (h : ∀ σ, σ ∈ H ↔ ∀ x, σ (f x) = f x)
    (r : ℝ) : H.relIndex (AbsGal.upper K r) = upperSize K L r := by
  have k {s : ℝ} (hs : -1 < s) : H.relIndex (AbsGal.upper K s) = upperSize K L s := by
    rw [upperSize_card f hs]
    let U := AbsGal.upper K s
    let P (g : L →ₐ[K] AlgClosure K) := ↑(height K L (s+1)) ≤ pair K f g
    have mem (g) : P g ↔ ∃ σ ∈ U, σ.toAlgHom.comp f = g := by
      simpa [U,P] using height_le_pair f g (show 0 < s+1 by linarith)
    let F (σ : U) : {g // P g} :=
      ⟨σ.val.toAlgHom.comp f,(mem _).mpr ⟨σ,σ.prop,rfl⟩⟩
    apply mod_card _ F
    · rintro ⟨g,hg⟩
      obtain ⟨σ,hσ,rfl⟩ := (mem g).mp hg
      exact ⟨⟨σ,hσ⟩,rfl⟩
    · intro a b
      rw [Subtype.ext_iff]
      change _ ↔ a.val⁻¹ * b.val ∈ H
      rw [h]
      change _ ↔ ∀ x, a.val.symm (b.val (f x)) = f x
      constructor
      · intro e x
        have he : a.val (f x) = b.val (f x) := DFunLike.congr_fun e x
        rw [← he, a.val.symm_apply_apply]
      · exact fun e ↦ AlgHom.ext fun x ↦
          (congrArg a.val (e x)).symm.trans (a.val.apply_symm_apply _)
  rcases le_or_gt r 0 with hr|hr
  · rw [AbsGal.upper_of_nonpos K hr, upperSize_of_nonpos K L hr]
    simpa using k (show (-1 : ℝ) < 0 by norm_num)
  · exact k (by linarith)

end

variable (L) in
lemma ended_aux
    (H : Subgroup (AbsGal K)) (hc : IsClosed (H : Set (AbsGal K)))
    (h : ∀ s, H.relIndex (AbsGal.upper K s) = upperSize K L s)
    (r : ℝ) : AbsGal.upperPlus K r ≤ H ↔ Ended K L r := by
  simp_rw [Ended, ← h, Subgroup.relIndex_eq_one]
  exact ⟨fun he _ hs ↦ (AbsGal.upper_le_upperPlus K hs).trans he, AbsGal.upperPlus_le K hc⟩

variable (f : ClosureHom K L) (hf : Continuous f.base)

include hf

theorem relIndex_upper (r : ℝ) :
    f.range.relIndex (AbsGal.upper K r) = upperSize K L r := by
  let := normedAlgebraOfIsometry f.base (f.base.isometry_of_continuous_local hf)
  have hff := f.base.finite_of_continuous_local hf
  exact relIndex_upper_aux (f.algEmb hff) f.range (fun _ ↦ f.mem_range_iff hff) r

theorem upper_le_range_iff (r : ℝ) :
    AbsGal.upper K r ≤ f.range ↔ upperSize K L r = 1 := by
  rw [← relIndex_upper f hf, Subgroup.relIndex_eq_one]

theorem upperPlus_le_range_iff (r : ℝ) :
    AbsGal.upperPlus K r ≤ f.range ↔ Ended K L r :=
  ended_aux _ _ (isCompact_range f.galMap.continuous).isClosed (relIndex_upper f hf) r

theorem map_upper_one {r : ℝ} (hr : upperSize K L r = 1) :
    (AbsGal.upper L (psi K L r)).map f.galMap.toMonoidHom = AbsGal.upper K r := by
  rw [← comap_upper f hf]
  exact Subgroup.map_comap_eq_self ((upper_le_range_iff f hf _).mpr hr)

theorem map_upperPlus_ended {r : ℝ} (hr : Ended K L r) :
    (AbsGal.upperPlus L (psi K L r)).map f.galMap.toMonoidHom = AbsGal.upperPlus K r := by
  rw [← comap_upperPlus f hf]
  exact Subgroup.map_comap_eq_self ((upperPlus_le_range_iff f hf _).mpr hr)

/-- If extensions have ended by b, no additional shift loss above b. -/
theorem upper_le_map_shift {b a : ℝ} (hb : 0 ≤ b) (he : Ended K L b) (ha : 0 < a) :
    AbsGal.upper K (b + a) ≤ (AbsGal.upper L (ramIndex K L * a)).map f.galMap.toMonoidHom := by
  have h : b < b + a := by linarith
  rw [← map_upper_one f hf (he _ h)]
  apply Subgroup.map_mono
  apply AbsGal.upper_antitone
  let := normedAlgebraOfIsometry f.base (f.base.isometry_of_continuous_local hf)
  have e := he.sub h.le
  rw [add_sub_cancel_left] at e
  linarith [(psi_nonneg K L).mpr hb]

end OAI.NumberTheory.Langlands.Ram
