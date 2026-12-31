module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Refrain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Skein

/-!
# Chorus
A finite sup of right translates; support and height control.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Refrain

open ArithmeticIntersections Arith Filter Topology WireSys SubRightAct
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (M : Subgroup (TimeGroup G)) [Finite M]

def chorus (f : Profile G) : Profile G :=
  letI := Fintype.ofFinite M
  (Finset.univ : Finset M).sup' Finset.univ_nonempty (fun z ↦ f.right z)

theorem chorus_induction (f : Profile G) (p : Profile G → Prop)
    (base : ∀ z ∈ M, p (f.right z)) (step : ∀ a, p a → ∀ b, p b → p (a ⊔ b)) :
    p (chorus M f) :=
  letI := Fintype.ofFinite M
  Finset.sup'_induction Finset.univ_nonempty (fun z : M ↦ f.right z) step
    (fun z _ ↦ base _ z.prop)

theorem chorus_lower (f : Profile G) {z} (hz : z ∈ M) (x) :
    f (x*z⁻¹) ≤ chorus M f x := by
  let := Fintype.ofFinite M
  exact Finset.le_sup' (fun z : M ↦ f.right z) (Finset.mem_univ ⟨z,hz⟩) x

theorem chorus_upper (f : Profile G) (x) :
    ∃ z ∈ M, chorus M f x ≤ f (x*z⁻¹) := by
  apply chorus_induction M f (fun a => ∃ z ∈ M, a x ≤ f (x*z⁻¹))
  · exact fun z hz ↦ ⟨z,hz,le_rfl⟩
  · intro a ha b hb
    rw [Profile.sup_apply]
    rcases le_total (a x) (b x) with h | h
    · rw [max_eq_right h]; exact hb
    · rw [max_eq_left h]; exact ha

theorem le_chorus (f : Profile G) : f ≤ chorus M f :=
  fun x ↦ by simpa using chorus_lower M f M.one_mem x

theorem chorus_mono : Monotone (chorus M) := by
  intro f g h x
  obtain ⟨z,hz,le⟩ := chorus_upper M f x
  exact le.trans ((h _).trans (chorus_lower M g hz x))

theorem chorus_zero : chorus M 0 = 0 := by
  refine le_antisymm ?_ (le_chorus M _)
  intro x
  obtain ⟨_,_,le⟩ := chorus_upper M 0 x
  exact le

theorem chorus_inv (f : Profile G) {z} (hz : z ∈ M) :
    (chorus M f).right z = chorus M f := by
  have aux (z) (hz : z ∈ M) (x) : chorus M f (x*z⁻¹) ≤ chorus M f x := by
    obtain ⟨t,ht,le⟩ := chorus_upper M f (x*z⁻¹)
    rw [mul_assoc, ← mul_inv_rev] at le
    exact le.trans (chorus_lower M f (M.mul_mem ht hz) x)
  ext x
  rw [Profile.right_apply]
  exact le_antisymm (aux z hz x) (by simpa using aux _ (M.inv_mem hz) (x*z⁻¹))

theorem chorus_skein {f g : Profile G} {U k z} (h : (f-g).Thin U k z) :
    Jet.Skein (chorus M f - chorus M g) U k
      ((z * ·) '' (M : Set (TimeGroup G))) := by
  have aux (x) : ∃ t ∈ M, (chorus M f - chorus M g) x ≤ (f-g) (x*t⁻¹) := by
    obtain ⟨t,ht,le⟩ := chorus_upper M f x
    refine ⟨t,ht,?_⟩
    rw [Profile.sub_apply, Profile.sub_apply]
    exact max_le_max (sub_le_sub le (chorus_lower M g ht x)) le_rfl
  constructor
  · intro x hx
    obtain ⟨t,ht,le⟩ := aux x
    refine ⟨z*t,⟨_,ht,rfl⟩,?_⟩
    rw [mul_inv_rev, ← mul_assoc]
    apply h.1
    change _ ≠ 0 at hx
    exact (lt_of_lt_of_le (lt_of_le_of_ne ((chorus M f - chorus M g).nonneg x)
      (Ne.symm hx)) le).ne'
  · intro x
    obtain ⟨_,_,le⟩ := aux x
    exact le.trans (h.2 _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Refrain
