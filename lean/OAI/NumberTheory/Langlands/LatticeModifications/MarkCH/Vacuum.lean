module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hecke
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Volume
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Vacuum is the unit-subgroup coinvariants
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MarkCH
open AG AG.Space _root_.CategoryTheory

universe u
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E}
    [ChowBM k] [Biv (Space k)] {a : ℕ}
    {W : Type u} [AddCommGroup W] [Module ℂ W]
    (ρ : J p k n σ →* Module.End ℂ W)

variable [PostmarkAPI p k n E]

lemma std_invariant {j : J p k n σ} (hj : j ∈ J.unit ..) (w : W) :
    std ρ (ρ j w) = std ρ w := by
  have h := (PostmarkAPI.seal_std (a := 0) j).mpr hj
  rw [Postmark.Seal, Postmark.mark_std] at h
  unfold std point
  nth_rw 1 [h]
  exact translate ..

variable [MarkProper p k n E] [Good (pt k)]
section
variable [ProperCancel (Space k)]

omit [PostmarkAPI p k n E] in
lemma inject_atom {z : Postmark p k n σ a} {j : J p k n σ}
    (hj : z.Seal j) (w : W) :
    inject ρ z.atom w = std ρ (ρ j⁻¹ w) := by
  erw [Postmark.atom, inject_post ρ z.peg (.id _) (Op.unit _), Op.unit_eval]
  unfold std point
  change of _ _ z.mark _ w = _
  erw [hj, ← translate _ _ (marked.std ..) j, ← Module.End.mul_apply, ← map_mul,
    mul_inv_cancel, map_one]
  rfl

lemma inject_atom_std (w : W) :
    inject ρ (Postmark.std p k n σ a).atom w = std ρ w := by
  rw [inject_atom ρ ((PostmarkAPI.seal_std 1).mpr (Subgroup.one_mem _)), inv_one, map_one]
  rfl


omit [ChowBM k] [Biv (Space k)] [MarkProper p k n E] [Good (pt k)] [ProperCancel (Space k)] in
lemma postmark_zero (z : Postmark p k n σ 0) : z = Postmark.std .. := by
  obtain ⟨j, hj⟩ := PostmarkAPI.exists_seal z
  exact hj.unique ((PostmarkAPI.seal_std j).mpr (Gauge.bounded_zero_iff.mp hj.bounded))

end
variable [CycleAPI k] [ChowPointAPI k]

lemma std_surjective : Function.Surjective (std ρ) := by
  have h : (std ρ).range.mkQ = 0 := by
    refine inject_ext ρ fun a x w => ?_
    change _ = (0 : MarkCH ρ [] ⧸ (std ρ).range)
    induction x using Postmark.induction with
    | zero => simp
    | add => simp_all only [map_add, LinearMap.add_apply, add_zero]
    | scale c x h =>
      rw [map_smul, LinearMap.smul_apply, ← Rat.cast_smul_eq_qsmul ℂ, map_smul, h, smul_zero]
    | atom z =>
      obtain ⟨j, hj⟩ := PostmarkAPI.exists_seal z
      rw [inject_atom ρ hj]
      simp
  intro x
  change x ∈ (std ρ).range
  rw [← Submodule.ker_mkQ (std ρ).range, h, LinearMap.ker_zero]
  trivial


variable [Orientation k] [FlatBasic k]

lemma hecke_std {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℚ M]
    (f : W →ₗ[ℂ] M) (hf : ∀ j ∈ J.unit .., ∀ w, f (ρ j w) = f w) (w) :
    hecke ρ f hf (std ρ w) = f w := by
  classical
  let : Unique (Postmark p k n σ 0) := { default := Postmark.std .., uniq := postmark_zero }
  rw [← inject_atom_std (a := 0), hecke_inject _ _ _ _ _ (fun _ => 1)]
  · simp [Postmark.weight_atom]
    exact fun h => (h rfl).elim
  intro z
  rw [postmark_zero z, PostmarkAPI.seal_std]
  exact Subgroup.one_mem _

/-- Fixed by the integral subgroup. -/
def ear : Submodule ℂ W where
  carrier := {w | ∀ j ∈ J.unit .., ρ j w = w}
  zero_mem' _ _ := map_zero _
  add_mem' h h' j hj := by rw [map_add, h j hj, h' j hj]
  smul_mem' _ _ h j hj := by rw [map_smul, h j hj]

open Classical in
/-- Empty-word class as an invariant weight. -/
def echo : MarkCH ρ [] →ₗ[ℂ] W :=
  let f := std ρ ∘ₗ (ear ρ).subtype
  if h : Function.Bijective f then (ear ρ).subtype ∘ₗ (LinearEquiv.ofBijective f h).symm
  else 0

open MeasureTheory
variable [J.Valid p k n σ] (lc : ∀ w, IsLocallyConstant (fun j => ρ j w))
include lc

lemma read_echo_integral (f : W →ₗ[ℂ] ℂ)
    {w} (hw : w ∈ ear ρ) (x) (hx : std ρ w = std ρ x) :
    f w = ∫ j in (J.unit p k n σ : Set _), f (ρ j x) ∂(J.haar ..) := by
  let K := J.unit p k n σ
  have i (x) : IntegrableOn (fun j => f (ρ j x)) (K : Set _) (J.haar ..) :=
    ((lc x).comp f).continuous.continuousOn.integrableOn_compact J.Valid.co.isCompact
  let g : W →ₗ[ℂ] ℂ :=
    { toFun := fun w => ∫ j in (K : Set _), f (ρ j w) ∂(J.haar ..)
      map_add' := fun w v => by simp only [map_add, integral_add (i w) (i v)]
      map_smul' := fun r w => by simp [integral_const_mul] }
  have hg : ∀ j ∈ K, ∀ y, g (ρ j y) = g y := by
    intro j hj y
    have h : (· * j) ⁻¹' (K : Set _) = K := Set.ext fun b => K.mul_mem_cancel_right hj
    simpa only [h, map_mul, Module.End.mul_apply] using!
      (measurePreserving_mul_right (J.haar ..) j).setIntegral_preimage_emb
        (Homeomorph.mulRight j).measurableEmbedding (fun j => f (ρ j y)) (K : Set _)
  change f w = g x
  rw [← hecke_std ρ g hg x, ← hx, hecke_std]
  symm
  change (∫ _ in _, _ ∂_) = _
  have h : (K : Set _).EqOn (fun j => f (ρ j w)) (fun _ => f w) :=
    fun _ hj => congrArg f (hw _ hj)
  rw [setIntegral_congr_fun J.Valid.co.isOpen.measurableSet h, setIntegral_const]
  simp [measureReal_def, J.Valid.one]

lemma std_ear_bijective : Function.Bijective (std ρ ∘ₗ (ear ρ).subtype) := by
  constructor
  · intro x y h
    apply Subtype.ext
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro f
    rw [map_sub, read_echo_integral ρ lc f x.property y.val h,
      read_echo_integral ρ lc f y.property _ rfl, sub_self]
  · classical
    intro z
    obtain ⟨x, rfl⟩ := std_surjective ρ z
    let K := J.unit p k n σ
    have : CompactSpace K := isCompact_iff_compactSpace.mp J.Valid.co.isCompact
    have h : (Set.range fun j : K => ρ j x).Finite :=
      ((lc x).comp_continuous continuous_subtype_val).range_finite
    let s := h.toFinset
    have hn : s.Nonempty := by simp [s, Set.range_nonempty]
    have stable (j) (hj : j ∈ K) (y) (hy : y ∈ s) : ρ j y ∈ s := by
      obtain ⟨a, rfl⟩ := h.mem_toFinset.mp hy
      exact h.mem_toFinset.mpr ⟨⟨_, K.mul_mem hj a.2⟩, by simp⟩
    have fixed : (∑ y ∈ s, y) ∈ ear ρ := by
      intro j hj
      rw [map_sum]
      refine Finset.sum_bij' (fun y _ => ρ j y) (fun y _ => ρ j⁻¹ y)
        (stable _ hj) (stable _ (K.inv_mem hj)) ?_ ?_ (fun _ _ => rfl)
      all_goals intro y _; rw [← Module.End.mul_apply, ← map_mul]; simp
    refine ⟨⟨_, (ear ρ).smul_mem (s.card : ℂ)⁻¹ fixed⟩, ?_⟩
    change std ρ ((_ : ℂ) • _) = _
    have const y (hy : y ∈ s) : std ρ y = std ρ x := by
      obtain ⟨a, rfl⟩ := h.mem_toFinset.mp hy
      exact std_invariant ρ a.2 x
    rw [map_smul, map_sum, Finset.sum_congr rfl const, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀]
    exact_mod_cast hn.card_pos.ne'

lemma std_echo (z) : std ρ (echo ρ z) = z := by
  simp only [echo, dite_eq_left (std_ear_bijective ρ lc)]
  exact (LinearEquiv.ofBijective _ (std_ear_bijective ρ lc)).apply_symm_apply z

lemma echo_mem (z) : echo ρ z ∈ ear ρ := by
  simp only [echo, dite_eq_left (std_ear_bijective ρ lc)]
  exact ((LinearEquiv.ofBijective _ (std_ear_bijective ρ lc)).symm z).2

lemma echo_std {w} (hw : w ∈ ear ρ) : echo ρ (std ρ w) = w :=
  congrArg Subtype.val ((std_ear_bijective ρ lc).1
    (a₁ := ⟨_, echo_mem ρ lc _⟩) (a₂ := ⟨w, hw⟩) (std_echo ρ lc _))

lemma echo_std_integral (f : W →ₗ[ℂ] ℂ) (w) :
    f (echo ρ (std ρ w)) = ∫ j in (J.unit p k n σ : Set _), f (ρ j w) ∂(J.haar ..) :=
  read_echo_integral ρ lc f (echo_mem ρ lc _) w (std_echo ρ lc _)

end OAI.NumberTheory.Langlands.LatticeModifications.MarkCH
