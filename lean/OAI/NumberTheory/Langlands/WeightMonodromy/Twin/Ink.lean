module

import Mathlib.Topology.Algebra.Module.FiniteDimension
public import OAI.ArithmeticGeometry.Langlands.Word.Sub
public import OAI.NumberTheory.Langlands.PagesDefs
import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Chunks
import OAI.NumberTheory.Langlands.Dot
import OAI.LinearAlgebra.Langlands.Saturate
import OAI.ArithmeticGeometry.Langlands.Word.Card

/-! The linear partition attached to a subspace on column words. Its mass
and the pairing with a second such partition. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands
open Word Module

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {ι : Type} [Fintype ι]
variable {n : ℕ}
local notation "p" => (resChar K : ℕ)

def ink (n : ℕ) (W : Submodule K (ι → K)) : Partn (ι → Word K n) :=
  Partn.ofFun (wordAnn n W).mkQ

lemma same_ink {W : Submodule K (ι → K)} {x y : ι → Word K n} :
    (ink n W).same x y ↔ x - y ∈ wordAnn n W :=
  Submodule.Quotient.eq _

lemma ink_mono : Monotone (ink (K := K) (ι := ι) n) := fun _ _ h _ _ h' ↦
  same_ink.mpr (wordAnn_anti h (same_ink.mp h'))

omit [LocalFld K] in
lemma dotAdj_isometric (e : (ι → K) ≃ₗ[K] (ι → K)) (he : ∀ x, ‖e x‖ = ‖x‖) (x) :
    ‖dotAdjEquiv e x‖ = ‖x‖ := by
  have hi (y) : ‖e.symm y‖ = ‖y‖ := by rw [← he, e.apply_symm_apply]
  apply le_antisymm (norm_dotAdj_le _ (fun z ↦ (he z).le) x)
  have := norm_dotAdj_le e.symm.toLinearMap (fun z ↦ (hi z).le) (dotAdjEquiv e x)
  rwa [← dotAdjEquiv_symm_apply, LinearEquiv.symm_apply_apply] at this

lemma redEquiv_dotAdj (e : (ι → K) ≃ₗ[K] (ι → K)) (he : ∀ x, ‖e x‖ = ‖x‖) :
    redEquiv n (dotAdjEquiv e) (dotAdj_isometric e he) = dotAdjEquiv (redEquiv n e he) := by
  apply LinearEquiv.ext
  intro x
  exact DFunLike.congr_fun
    (redLin_dotAdj (n:=n) (f:=e.toLinearMap) (fun x ↦ (he x).le)) x

/-- Any such partition collapses to reading after coordinate change. -/
lemma ink_coordinates (W : Submodule K (ι → K)) :
    ∃ (s : Set ι) (f : (ι → K) ≃ₗ[K] (ι → K)) (hf : ∀ x, ‖f x‖ = ‖x‖),
      Nat.card s = finrank K W ∧
      ∀ n x y, (ink n W).same x y ↔ ∀ i ∈ s, redEquiv n f hf x i = redEquiv n f hf y i := by
  obtain ⟨s,e,hc,he,h,_⟩ := exists_isometric_coordinates W
  have hi (y) : ‖e.symm y‖ = ‖y‖ := by rw [← he, e.apply_symm_apply]
  refine ⟨s, _, dotAdj_isometric e.symm hi, hc, fun n x y ↦ ?_⟩
  have ee : redEquiv n e.symm hi = (redEquiv n e he).symm :=
    LinearEquiv.ext fun _ ↦ rfl
  rw [redEquiv_dotAdj e.symm hi, ee, same_ink, mem_wordAnn_iff_support s e he h]
  simp only [Set.notMem_compl_iff, map_sub, Pi.sub_apply, sub_eq_zero]

lemma count_ink (W : Submodule K (ι → K)) :
    (ink n W).count = Nat.card (Word K n) ^ finrank K W := by
  classical
  obtain ⟨s,f,hf,hc,h⟩ := ink_coordinates W
  let q : Page (ι → Word K n) ι := ⟨fun _ ↦ Word K n, (redEquiv n f hf).toEquiv⟩
  have e : ink n W = q.part s :=
    Partn.ext fun x y ↦ (h n x y).trans q.same_part.symm
  rw [e, q.count_part, ← hc]
  simp [q, Nat.card_eq_fintype_card]

lemma mass_ink (W : Submodule K (ι → K)) :
    (ink n W).mass = finrank K W * Real.log (Nat.card (Word K n)) := by
  rw [Partn.mass, count_ink, Nat.cast_pow, Real.log_pow]

private theorem split_open (W U : Submodule K (ι → K)) :
    ∃ s : ℕ, ∀ x ∈ W ⊔ U, ‖x‖ ≤ 1 →
      ∃ y ∈ W, ∃ z ∈ U, ‖y‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧ y + z = (p : K) ^ s • x := by
  let f : W × U →ₗ[K] ↥(W ⊔ U) :=
    (Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right)
  have hf : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨y,hy⟩,⟨z,hz⟩), rfl⟩
  have hm := (f.isOpenMap_of_finiteDimensional hf).image_mem_nhds
    (Metric.ball_mem_nhds (0 : W × U) zero_lt_one)
  rw [map_zero] at hm
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hm
  have hp : ‖(p : K)‖ < 1 := (resChar_eq_iff _ _).mp rfl
  obtain ⟨s,hs⟩ := exists_pow_lt_of_lt_one hε hp
  refine ⟨s,fun x hx hx' ↦ ?_⟩
  have hx0 : (p : K) ^ s • (⟨x,hx⟩ : ↥(W ⊔ U)) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hx') hs
  obtain ⟨a,ha,ha'⟩ := he hx0
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at ha
  exact ⟨a.1, a.1.2, a.2, a.2.2, ha.1.le, ha.2.le, congrArg Subtype.val ha'⟩

/-- Joint annulus maps to the correct annulus with a bounded loss of digits. -/
private theorem shorten (W U : Submodule K (ι → K)) :
    ∃ s : ℕ, ∀ {m n} (_ : s + m ≤ n) (h : m ≤ n)
      (v : ι → Word K n), v ∈ wordAnn n W → v ∈ wordAnn n U →
        reduce h ∘ v ∈ wordAnn m (W ⊔ U) := by
  obtain ⟨s,hs⟩ := split_open W U
  refine ⟨s,?_⟩
  rintro m n hsm h v hw hu a ⟨x,hx,hxa⟩
  obtain ⟨y, hy, z, hz, hy', hz', e⟩ := hs x hx hxa.norm_le
  have rp : Red (p : K) (p : Word K n) :=
    ⟨(p : integers K), by simp, map_natCast ..⟩
  have rx := redVec_self (n:=n) hxa.norm_le
  have ry := redVec_self (n:=n) hy'
  have rz := redVec_self (n:=n) hz'
  have ryz := ry.add rz
  rw [e] at ryz
  have he := ryz.unique (rx.smul (rp.pow s))
  have t : (p : Word K n) ^ s * (redVec n x ⬝ᵥ v) = (p : Word K n)^s * 0 := by
    rw [mul_zero, ← smul_eq_mul, ← smul_dotProduct, ← he, add_dotProduct]
    rw [hw _ ⟨_, hy, ry⟩, hu _ ⟨_, hz, rz⟩, add_zero]
  have ht := Chunks.mul_cancel hsm t
  have ea : reduce h ∘ redVec n x = a := hxa.unique (fun i ↦ (rx i).reduce h) |>.symm
  rw [← ea]
  simpa only [dotProduct, map_sum, map_mul, map_zero, Function.comp_apply] using ht

private lemma lower (W U : Submodule K (ι → K)) :
    ∃ s : ℕ, ∀ {m n}, s + m ≤ n →
      (ink m (W ⊔ U)).mass ≤ (ink n W ⊔ ink n U).mass := by
  obtain ⟨s,hs⟩ := shorten W U
  refine ⟨s,?_⟩
  intro m n h
  have hm : m ≤ n := by omega
  let r : (ι → Word K n) → (ι → Word K m) := fun x ↦ reduce hm ∘ x
  have hr : Function.Surjective r := fun v ↦ by
    choose x hx using fun i ↦ reduce_surjective hm (v i)
    exact ⟨x, funext hx⟩
  rw [Partn.mass, ← Partn.count_comap («p» := ink m _) hr]
  apply Partn.mass_mono
  rw [Partn.le_def]
  intro x y hxy
  rw [Partn.same_comap, same_ink]
  have h' := Partn.same_sup.mp hxy
  have he : r x - r y = r (x-y) := funext fun _ ↦ (map_sub _ _ _).symm
  rw [he]
  exact hs h _ _ (same_ink.mp h'.1) (same_ink.mp h'.2)

def margin (n : ℕ) (W U : Submodule K (ι → K)) : ℝ :=
  (ink n W).mass + (ink n U).mass - (ink n W ⊔ ink n U).mass

open Filter in
theorem margin_bound (W U : Submodule K (ι → K)) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      |margin n W U - (finrank K ↥(W ⊓ U)) * Real.log (Nat.card (Word K n))| ≤ C := by
  obtain ⟨s,hs⟩ := lower W U
  refine ⟨(ink s (W ⊔ U)).mass, ?_⟩
  filter_upwards [eventually_ge_atTop s] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hl := hs (le_refl (s+m))
  have hu : (ink (s+m) W ⊔ ink (s+m) U).mass ≤ (ink (s+m) (W ⊔ U)).mass :=
    Partn.mass_mono (sup_le (ink_mono le_sup_left) (ink_mono le_sup_right))
  have hdim : (finrank K ↥(W ⊓ U) : ℝ) =
      finrank K W + (finrank K U : ℝ) - finrank K ↥(W ⊔ U) := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq W U
  have e : (ink (s+m) (W ⊔ U)).mass =
      (ink s (W ⊔ U)).mass + (ink m (W ⊔ U)).mass := by
    simp only [mass_ink, Nat.card_eq_fintype_card, card, Nat.cast_pow, Real.log_pow,
      Nat.cast_mul, Nat.cast_add]
    ring
  have e' : margin (s+m) W U - (finrank K ↥(W ⊓ U)) * Real.log (Nat.card (Word K (s+m))) =
      (ink (s+m) (W ⊔ U)).mass - (ink (s+m) W ⊔ ink (s+m) U).mass := by
    simp only [margin, mass_ink, hdim]
    ring
  rw [e', abs_of_nonneg (sub_nonneg.mpr hu), e]
  linarith only [hl]

lemma margin_eq_dot (W U : Submodule K (ι → K))
    {α : Type} [Fintype α] (q : Page (ι → Word K n) α) (s t : Set α)
    (hs : ink n W = q.part s) (ht : ink n U = q.part t) :
    margin n W U = q.dot (s.indicator 1) (t.indicator 1) := by
  classical
  rw [margin, hs, ht, ← q.part_union, q.dot_indicator]
  simp only [q.mass_part_indicator, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : i ∈ s <;> by_cases hy : i ∈ t <;> simp [hx, hy]

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin
