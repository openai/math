module

public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Estimate
public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Pairing

/-!
# Lifting interpolation to horizontal disks

The submean inequality for a matching penalty transfers approximate interpolation from Veronese
disks to horizontal disks shrinking to the identity.
-/

public section
noncomputable section

open OAI.Analysis

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open OAI.Analysis.MatrixNorm

open Microstates CAT Matrix Metric Growth Filter Topology

local notation "Mat" I:max => Matrix I I ℂ
local notation "D" => closedBall (0 : ℂ) 1

variable {ι : Type} {M : DigitScale ι} {d : ℕ} {α : Type} [Fintype α] [DecidableEq α]

section
open scoped Matrix.Norms.Operator

variable {deg : α → ℤ}

theorem Horizontal.left {g : ℂ → Mat α} (hg : Horizontal deg g)
    {B : Mat α} (hB : IsUnit B) :
    Horizontal deg (fun z => B * g z) where
  hol := analyticOnNhd_const.mul hg.hol
  step z hz := by
    erw [deriv_const_mul B ((hg.hol z hz).differentiableAt), Matrix.mul_inv_rev,
      ← mul_assoc, mul_assoc (g z)⁻¹, (InversePair.of_isUnit hB).left, mul_one]
    exact hg.step z hz

theorem Horizontal.continuousOn {g : ℂ → Mat α} (hg : Horizontal deg g) :
    ContinuousOn g D :=
  hg.hol.continuousOn

end

open scoped Matrix.Norms.Frobenius

abbrev weight (p : α → Fin d) (i : α) : ℤ := (p i).val

variable {p : α → Fin d} {g : ι → ℂ → Mat α}

theorem ShrinkingDisk.route (hg : ShrinkingDisk M.U (weight p) g) (B : ι → Mat α)
    (hB : Tendsto B M.U (𝓝 1)) :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε M.U (𝓝 0) ∧
      ∀ᶠ i in M.U, Route p (ε i) (fun z => B i * g i z) := by
  have : Nonempty D := ⟨0,by simp⟩
  have unit := hB.eventually (Units.isOpen.mem_nhds isUnit_one)
  let f i z := ‖B i * g i z - 1‖
  have hm : ∀ᶠ i in M.U, ∃ w : D, IsMaxOn (f i) D w := by
    filter_upwards [hg.horiz] with i hi
    obtain ⟨w,hw,h⟩ := (isCompact_closedBall ..).exists_isMaxOn
      ⟨0,by simp⟩ (f:=f i)
      (((continuousOn_const.mul hi.continuousOn).sub continuousOn_const).norm)
    exact ⟨⟨w,hw⟩,h⟩
  let w i : D := Classical.epsilon fun z : D => IsMaxOn (f i) D z
  let ε i := f i (w i) + M.weight i
  have pos (i) : 0 < ε i :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) (M.weight_pos _)
  have small : Tendsto ε M.U (𝓝 0) := by
    simpa using! (((hB.mul (hg.tendsto w)).sub
      (tendsto_const_nhds (x:=(1 : Mat α)))).norm.add M.weight_tendsto)
  refine ⟨ε,pos,small,?_⟩
  filter_upwards [hg.horiz,unit,hm, small.eventually (ge_mem_nhds (show 0 < (1:ℝ)/2 by norm_num))]
    with i hi hu max le
  have peak : IsMaxOn (f i) D (w i) := Classical.epsilon_spec max
  exact ⟨pos i, le, fun _ hz => le_add_of_le_of_nonneg (peak hz) (M.weight_pos i).le, hi.left hu⟩

/-- Frame sequences act pointwise on pad states. -/
@[expose] def act [StateSpace.Facts] [Ready] (H : ι → Mat α)
    (v : M.Micro α) : M.Micro α :=
  fun i => (M.microstates i).gl (H i) (v i)

/-- One string becomes many parallel copies. -/
@[expose] def copies [StateSpace.Facts] (α : Type) [Finite α] {β : Type} [Finite β]
    (x : M.Micro β) : M.Micro (α × β) :=
  fun i => (M.microstates i).tensorRows (fun _ => x i)

variable [StateSpace.Facts] [Ready]

/-- Input about the string. -/
structure Seeds [GLAction] (x : M.Micro (Fin d)) : Prop where
  maxwell (i) : Maxwell (x i)
  nearly (r : ι → ℝ) (pos : ∀ i, 0 < r i) (small : Tendsto r M.U (𝓝 0)) :
    ∃ η : ι → ℝ, M.Negligible η ∧
      ∀ᶠ i in M.U, (reel (M.microstates i) d).Almost (x i) (r i) (η i)

/-- Orbit boundedness, tested by decaying factors. -/
@[expose] def Marked (v : M.Micro α) : Prop :=
  ∀ H : ι → Mat α, (∀ i, Close (H i)) →
    ∀ ε : ι → ℝ, Tendsto ε M.U (𝓝 0) →
      M.Negligible (fun i => ε i * dist (act H v i) (v i))

abbrev Fees (M : DigitScale ι) (α : Type) [Finite α] (d : ℕ) :=
  ∀ i : ι, (M.microstates i).Pad (α × Fin d) → (M.microstates i).Pad α → ℝ

/-- External criterion: a penalty matching states. -/
structure Test (p : α → Fin d) (e : M.Micro (α × Fin d)) (v : M.Micro α)
    (P : Fees M α d) : Prop where
  penalty (i) : Penalty (P i)
  linked (U : ι → Mat (α × Fin d)) (H : ι → Mat α)
    (hu : ∀ i, Close (U i)) (hl : ∀ i, Linked p (U i) (H i)) :
    M.Negligible (fun i => P i (act U e i) (act H v i))
  recognize (y : M.Micro α) (h : M.Negligible fun i => P i (e i) (y i)) :
    M.Negligible fun i => dist (v i) (y i)

variable {x : M.Micro (Fin d)} {v : M.Micro α} {P : Fees M α d}

private theorem Marked.uniform (h : Marked v)
    {ε : ι → ℝ} (pos : ∀ i, 0 < ε i) (small : Tendsto ε M.U (𝓝 0)) :
    ∃ B : ι → ℝ, M.Negligible (fun i => ε i * B i) ∧
      ∀ᶠ i in M.U, ∀ H, Close H → dist ((M.microstates i).gl H (v i)) (v i) ≤ B i := by
  have : Nonempty {H : Mat α // Close H} := ⟨1, Close.one⟩
  obtain ⟨b,hb,bd⟩ := Scale.negligible_uniform (.of_forall M.weight_pos)
    (fun i (H : {H : Mat α // Close H}) =>
      ε i * dist ((M.microstates i).gl H (v i)) (v i))
    (fun H => h _ (fun i => (H i).property) ε small)
  refine ⟨fun i => b i / ε i,
    hb.congr (.of_forall fun i => (mul_div_cancel₀ _ (pos i).ne').symm),
    bd.mono fun i hi H hH => ?_⟩
  exact (le_div_iff₀' (pos i)).mpr ((le_abs_self _).trans (hi ⟨H,hH⟩))

private theorem Test.uniform {e} (h : Test p e v P) :
    ∃ ρ, M.Negligible ρ ∧
      ∀ᶠ i in M.U, ∀ U H, Close U → Linked p U H →
        P i ((M.microstates i).gl U (e i)) ((M.microstates i).gl H (v i)) ≤ ρ i := by
  let X := {t : Mat (α × Fin d) × Mat α // Close t.1 ∧ Linked p t.1 t.2}
  have : Nonempty X := ⟨(1,1), Close.one, Linked.one⟩
  obtain ⟨b,hb,bd⟩ := Scale.negligible_uniform (.of_forall M.weight_pos)
    (fun i (t : X) => P i ((M.microstates i).gl t.val.1 (e i)) ((M.microstates i).gl t.val.2 (v i)))
    (fun t => h.linked _ _ (fun i => (t i).property.1) (fun i => (t i).property.2))
  exact ⟨b,hb, bd.mono fun _ hi U H hu hl => (le_abs_self _).trans (hi ⟨(U,H),hu,hl⟩)⟩

variable [GLAction]

/-- Horizontal pad interpolation from string interpolation. -/
theorem emerge (seed : Seeds x) (marker : Marked v) (test : Test p (copies α x) v P)
    (hg : ShrinkingDisk M.U (weight p) g) :
    ∃ Y : ∀ i : ι, ℂ → (M.microstates i).Pad α,
      (∀ i, WHolo (Y i) D) ∧
      (∀ z : ι → D, M.Negligible fun i =>
        dist ((M.microstates i).gl (g i (z i)) (v i)) (Y i (z i))) := by
  classical
  have good : ∀ᶠ i in M.U, Continuous
      (fun z : Circle => (M.microstates i).gl (g i z) (v i)) := by
    filter_upwards [hg.isUnit,hg.horiz] with i ui hi
    have cg := hi.continuousOn.comp_continuous (show Continuous (fun z : Circle => (z:ℂ))
      from continuous_subtype_val) (fun _ => by simp)
    exact continuous_iff_continuousAt.mpr fun z => (M.microstates i).tendsto_gl
      (.of_isUnit (ui _ (by simp))) (cg.tendsto z) tendsto_const_nhds
  let u i : C(Circle, (M.microstates i).Pad α) :=
    if h : Continuous _ then
      ⟨fun z => (M.microstates i).gl (g i z) (v i), h⟩ else .const _ (v i)
  refine ⟨fun i => fill (u i), fun _ => wholo_fill _, fun z => ?_⟩
  let inv i := (g i (z i))⁻¹
  obtain ⟨ε,pos,small,routes⟩ := hg.route inv (hg.tendsto_inv z)
  obtain ⟨B,hB,m⟩ := marker.uniform pos small
  obtain ⟨ρ,hρ,l⟩ := test.uniform
  obtain ⟨η,hη,a⟩ := seed.nearly (fun i => 4*√(ε i))
    (fun i => by have := pos i; positivity)
    (by simpa using small.sqrt.const_mul 4)
  obtain ⟨K,_,run⟩ := fare p
  have quiet : M.Negligible (fun i =>
      P i (copies α x i) ((M.microstates i).gl (inv i) (fill (u i) (z i)))) := by
    refine (((hρ.add (hη.const_mul (6 * √(Fintype.card α)))).add
      (Scale.negligible_const M.weight_tendsto 1)).add (hB.const_mul K)).mono
        (fun i => (test.penalty i).nonneg ..) ?_
    filter_upwards [good,hg.isUnit,routes,m,l,a] with i ci ui ri mi li ai
    have iu : InversePair (inv i) (g i (z i)) :=
      (InversePair.of_isUnit (ui _ (z i).property)).symm
    refine run (seed.maxwell i) ai (test.penalty i) mi li ri
      ((wholo_fill (u i)).map ((M.microstates i).wMap_gl iu)) ?_ _ (z i).property iu.right
    intro w
    rw [Function.comp_apply, fill_circle,
      Microstates.gl_mul _ iu (.of_isUnit (ui _ (by simp)))]
    simp only [u, dite_eq_left ci]
    rfl
  refine (test.recognize _ quiet).congr ?_
  filter_upwards [hg.isUnit] with i ui
  have iu := InversePair.of_isUnit (ui _ (z i).property)
  unfold inv
  rw [← (M.microstates i).dist_gl iu, Microstates.gl_gl _ iu]

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
