module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Profiles
public import OAI.NumberTheory.Langlands.Bose.Body.BodyOps

/-!
# Approximating square angular taps by layouts

The true taps used in the meter are convex along each square face.
They need not be continuous across corners. This file approximates
them by polygon profiles after subtracting a (large) constant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Filter Analysis.Langlands.Square Bose
open scoped RealInnerProductSpace

def Realized (p : Profile) (t : ℝ) (B : Body) : Prop :=
  ∀ a ∈ arc, B (dir a) = p a + t

lemma Realized.later {p : Profile} {s t : ℝ} {B : Body} (hp : Realized p s B)
    (hst : s ≤ t) : Realized p t (B + Body.square (t - s)) := by
  intro a ha
  rw [Body.add_apply, hp a ha, Body.square_apply _ (sub_nonneg.mpr hst), D_dir ha]
  ring

lemma Realized.sup {p q : Profile} {t : ℝ} {B C : Body}
    (hp : Realized p t B) (hq : Realized q t C) : Realized (p ⊔ q) t (B ⊔ C) := by
  intro a ha
  rw [Body.sup_apply, hp a ha, hq a ha, max_add_add_right]
  rfl

/-- Normalized profile of a body. -/
def outline (B : Body) (t : ℝ) : Profile := fun a => B (dir a) - t

lemma outline_realized (B : Body) (t : ℝ) : Realized (outline B t) t B :=
  fun _ _ => (sub_add_cancel ..).symm

lemma outline_isTap (B : Body) (t : ℝ) : IsTap (outline B t) := by
  classical
  suffices h : IsTap (fun a => B (dir a)) by
    unfold outline
    simpa [sub_eq_add_neg, Pi.add_def] using h.add (IsTap.const (-t))
  have hi (x : ℂ) : IsTap (fun a => ⟪dir a,x⟫) := by
    convert IsTap.aff (fun i => ⟪axis (i+1),x⟫) (fun i => ⟪axis i,x⟫) using 1
    funext ⟨i,s⟩
    rw [dir_eq, inner_add_left, real_inner_smul_left]
    ring
  simp only [Body.apply_eq]
  generalize_proofs hB
  generalize B.pts = s at *
  induction hB using Finset.Nonempty.cons_induction with
  | singleton x => simpa using hi x
  | cons x s h hs ih =>
    simp_rw [Finset.sup'_cons hs]
    exact (hi x).sup ih

/-- Sequence of bodies approximating the profile. -/
structure Sketch (p : Profile) (B : ℕ → Body) : Prop where
  le (n : ℕ) (a) : p a ≤ outline (B n) n a
  bound : ∃ C : ℝ, ∀ n : ℕ, ∀ a ∈ arc, outline (B n) n a ≤ C
  eq (a) : a ∈ arcOpen → ∀ᶠ n : ℕ in atTop, outline (B n) n a = p a

namespace Sketch

lemma sup {p q : Profile} {B C : ℕ → Body} (hp : Sketch p B) (hq : Sketch q C) :
    Sketch (p ⊔ q) (B ⊔ C) := by
  have e (n : ℕ) (a) : outline ((B ⊔ C) n) n a =
      max (outline (B n) n a) (outline (C n) n a) := by
    simp [outline, sub_eq_add_neg, max_add_add_right]
  constructor
  · intro n a
    rw [e]
    exact max_le_max (hp.le n a) (hq.le n a)
  · obtain ⟨M,hM⟩ := hp.bound
    obtain ⟨N,hN⟩ := hq.bound
    exact ⟨max M N, fun n a ha => (e n a).trans_le (max_le_max (hM n a ha) (hN n a ha))⟩
  · intro a ha
    filter_upwards [hp.eq a ha, hq.eq a ha] with n h k
    rw [e,h,k]
    rfl

lemma aff (f g : Face → ℝ) : ∃ B, Sketch (fun a => f a.1 * a.2 + g a.1) B := by
  classical
  let v (i : Face) := (g i) • axis i + (f i) • axis (i+1)
  let x (n : ℕ) (i : Face) := v i + (n:ℝ) • axis i
  let B (n : ℕ) : Body := ⟨insert 0 (Finset.univ.image (x n)), Finset.mem_insert_self ..⟩
  let p (a : Angle) := f a.1 * a.2 + g a.1
  have h (n : ℕ) (a) (i : Face) :
      ⟪dir a,x n i⟫ = ⟪dir a,v i⟫ + n * proj i (dir a) := by
    rw [proj, ← real_inner_comm (axis i)]
    unfold x
    rw [inner_add_right, real_inner_smul_right]
  have he (n : ℕ) (a) : ⟪dir a,x n a.1⟫ = p a + n := by
    rw [h, proj_dir, mul_one]
    congr 1
    unfold p v
    rw [real_inner_comm, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ← proj, ← proj, proj_dir, proj_next_dir]
    ring
  have low (n : ℕ) (a) : p a ≤ outline (B n) n a := by
    rw [outline, le_sub_iff_add_le, ← he]
    exact (B n).inner_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ a.1)))
  have up (n : ℕ) (a) (y : ℝ) (hy : 0 ≤ y + n) (hi : ∀ i, ⟪dir a,x n i⟫ ≤ y + n) :
      outline (B n) n a ≤ y := by
    obtain ⟨z,hz,e⟩ := (B n).exists_eq (dir a)
    rw [outline, e, sub_le_iff_le_add]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rwa [inner_zero_right]
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hz
    exact hi i
  refine ⟨B,low,?_,?_⟩
  · obtain ⟨C,hC⟩ := (Set.finite_range (fun i => 2 * ‖v i‖)).bddAbove
    refine ⟨max C 0, fun n a ha => up n a _ (by positivity) fun i => ?_⟩
    rw [h]
    refine add_le_add ((real_inner_le_norm ..).trans ?_) (mul_le_of_le_one_right
      (by positivity) ((proj_le_D i _).trans_eq (D_dir ha)))
    have : ‖dir a‖ ≤ 2 := by simpa [D_dir ha] using norm_le (dir a)
    exact (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans
      ((hC ⟨i,rfl⟩).trans (le_max_left ..))
  · intro a ha
    have hall : ∀ᶠ n : ℕ in atTop, ∀ i, ⟪dir a,x n i⟫ ≤ p a + n := by
      rw [eventually_all]
      intro i
      obtain rfl | hne := eq_or_ne i a.1
      · exact Eventually.of_forall fun n => (he n a).le
      have hi := proj_dir_lt i ha hne
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
        ((⟪dir a,v i⟫ - p a)/(1 - proj i (dir a))))] with n hn
      rw [div_le_iff₀ (by linarith)] at hn
      rw [h]
      linarith
    filter_upwards [hall,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-p a))] with n hi hn
    exact le_antisymm (up n a _ (by linarith) hi) (low n a)

end Sketch

lemma IsTap.exists_sketch {p : Profile} (hp : IsTap p) : ∃ B, Sketch p B := by
  induction hp with
  | aff => exact Sketch.aff ..
  | sup _ _ hp hq =>
    obtain ⟨B,hB⟩ := hp
    obtain ⟨C,hC⟩ := hq
    exact ⟨_, hB.sup hC⟩

open Classical in
def sketch (p : Profile) : ℕ → Body :=
  if hp : IsTap p then hp.exists_sketch.choose else 0

lemma IsTap.sketch_ok {p : Profile} (hp : IsTap p) : Sketch p (sketch p) := by
  rw [sketch, dite_eq_left hp]
  exact hp.exists_sketch.choose_spec

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
