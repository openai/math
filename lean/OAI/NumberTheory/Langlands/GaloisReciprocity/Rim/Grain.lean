module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Law
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Stamp
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Rim
open Filter _root_.MeasureTheory ArithmeticIntersections
open scoped Classical

variable {K : Sky} {H : GField} {L : ℝ}
  {π : K.G →ₜ* H.G} {s : Side} {C : Set H.G}
  {X : Shape K} {I : FBand L} {a : ℝ}

/-! Flat-band geometry for surface winding. Split by label in
deck coordinates; the pieces have a particularly simple profile there. -/

theorem mass_adjoint (f : Profile K.G) : f.adjoint.mass = f.moment := by
  unfold Profile.mass Profile.moment
  simp_rw [Profile.adjoint_apply]
  exact integral_inv_eq_self (fun z => TimeGroup.scale z * f z) _

theorem mass_sight (s : Side) (f : Profile K.G) : (sight s f).mass = s.mass f := by
  cases s
  · rfl
  · exact mass_adjoint f

theorem moment_sight (s : Side) (f : Profile K.G) :
    (sight s f).moment = s.flip.mass f := by
  cases s
  · rfl
  · change f.adjoint.moment = f.mass
    rw [← mass_adjoint, Profile.adjoint_adjoint]

theorem measurable_label : Measurable (label s π) := by
  have h : Measurable (fun z : K.Z => π z.2) := π.continuous.measurable.comp measurable_snd
  cases s
  · exact h
  · exact h.inv

/-- Location restriction by one label, same ranking as X. -/
def grain (s : Side) (π : K.G →ₜ* H.G) (X : Shape K) (β : H.G) : Shape K :=
  ⟨X.side, X.thick.restrict ((measurable_label (s:=s) (π:=π)) (measurableSet_singleton β))⟩

@[simp] theorem side_grain (β : H.G) : (grain s π X β).side = X.side := rfl

theorem thick_grain (β : H.G) (z : K.Z) :
    (grain s π X β).thick z = if label s π z = β then X.thick z else 0 := by
  simp [grain, Set.indicator]

theorem grain_mask (β : H.G) : (grain s π X β).Mask X := by
  filter_upwards with z
  rw [thick_grain]; split <;> simp

theorem grain_label {β : H.G} {z} (h : (grain s π X β).thick z ≠ 0) :
    label s π z = β := by
  by_contra ne
  exact h (by rw [thick_grain, ite_eq_right ne])

theorem sight_grain (β : H.G) (z : K.Z) :
    sight s (grain s π X β).thick z = if π z.2 = β then sight s X.thick z else 0 := by
  cases s
  · exact thick_grain β z
  · simp only [sight, Profile.adjoint_apply, thick_grain, label, Prod.snd_inv,
      map_inv, inv_inv]
    split <;> simp

theorem paint_apply (π : K.G →ₜ* H.G) (I : FBand L) (C : Set H.G) (a : ℝ) (z : K.Z) :
    (Profile.colored I.lo I.hi C a).pull π z =
      if z.1.toAdd ∈ I.region ∧ π z.2 ∈ C then max a 0 else 0 := by
  rw [Profile.pull_apply, Profile.colored, Profile.coe_bar]
  simp only [Set.indicator, TimeGroup.mem_rect]
  congr

open Measure in
theorem Flat.labels (h : Flat X s π C I a) :
    ∀ᵐ z ∂K.κ, X.thick z ≠ 0 → label s π z ∈ C := by
  have f : ∀ᵐ z ∂K.κ, sight s X.thick z ≠ 0 → π z.2 ∈ C := by
    filter_upwards [h] with z hz
    rw [hz, paint_apply]
    contrapose!
    intro ne
    rw [ite_eq_right (fun hz => ne hz.2)]
  cases s
  · exact f
  · filter_upwards [(quasiMeasurePreserving_inv K.κ).tendsto_ae.eventually f]
    simp +contextual [sight, label, (TimeGroup.scale_pos _).ne']

theorem partition_of_labels [Fintype C]
    (h : ∀ᵐ z ∂K.κ, X.thick z ≠ 0 → label s π z ∈ C) :
    X.Partition (fun β : C => grain s π X β) where
  side _ := rfl
  mask _ := grain_mask _
  ae := by
    filter_upwards [h] with z hz
    by_cases ne : X.thick z = 0
    · simp [thick_grain, ne]
    rw [Fintype.sum_eq_single (⟨_, hz ne⟩ : C)]
    · simp [thick_grain]
    · intro β hb
      rw [thick_grain, ite_eq_right (fun e => hb (Subtype.ext e.symm))]

theorem Flat.partition [Fintype C] (h : Flat X s π C I a) :
    X.Partition (fun β : C => grain s π X β) :=
  partition_of_labels h.labels

theorem Flat.grain_flat (h : Flat X s π C I a) {β} (hb : β ∈ C) :
    Flat (grain s π X β) s π {β} I a := by
  filter_upwards [h] with z hz
  rw [sight_grain, hz, paint_apply, paint_apply]
  by_cases e : π z.2 = β
  · simp [e, hb]
  · simp [e]

theorem sight_head (t : ℝ) (z : K.Z) :
    sight s (X.head t).thick z = max (min t 1) 0 * sight s X.thick z := by
  cases s
  · exact X.thick_head _ _
  · simp only [sight, Profile.adjoint_apply, Shape.thick_head]
    rw [mul_left_comm]

theorem Flat.head_flat (h : Flat X s π C I a) (t : ℝ) :
    Flat (X.head t) s π C I (a * min (max t 0) 1) := by
  rw [inf_sup_right, min_eq_left (show (0:ℝ) ≤ 1 by norm_num)]
  filter_upwards [h] with z hz
  rw [sight_head, hz, paint_apply, paint_apply]
  split
  · rw [mul_comm, max_mul_of_nonneg _ _ (le_max_right ..), zero_mul]
  · rw [mul_zero]

theorem Flat.meters (h : Flat X s π C I a) (hπ : Function.Surjective π) :
    s.mass X.thick = (Profile.colored I.lo I.hi C a).mass ∧
    s.flip.mass X.thick = (Profile.colored I.lo I.hi C a).moment := by
  constructor
  · rw [← mass_sight, ← Profile.mass_pull _ π hπ]
    exact Side.low.mass_congr h
  · rw [← moment_sight, ← Profile.moment_pull _ π hπ]
    exact Side.high.mass_congr h

theorem side_dichotomy (s t : Side) : t = s ∨ t = s.flip := by
  cases s <;> cases t <;> simp

theorem Flat.equal_mass (h : Flat X s π C I a) (hπ : Function.Surjective π)
    (b c : C) : (grain s π X b).mass = (grain s π X c).mass := by
  unfold Shape.mass
  rw [side_grain, side_grain]
  have hm (b : C) := (h.grain_flat b.property).meters hπ
  rcases side_dichotomy s X.side with e|e
  · rw [e, (hm b).1, (hm c).1, Winding.stamp_mass I, Winding.stamp_mass I]
  · rw [e, (hm b).2, (hm c).2, Winding.stamp_moment I, Winding.stamp_moment I]

end Rim
end OAI.NumberTheory.Langlands.GaloisReciprocity
