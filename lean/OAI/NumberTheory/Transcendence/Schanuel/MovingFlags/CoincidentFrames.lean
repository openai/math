module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Disc

/-!
# Profiles with coincident frames

A profile may have the same frame in both components and have independent coordinate
weights and degrees. We give interpolation and arrow criteria for these profiles,
following the horizontal disc criterion in `Schanuel.MovingFlags`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open OAI.NumberTheory.Transcendence.Schanuel Filter Matrix Specialization MovingFlags

variable {ι I J : Type*} {u : Ultrafilter ι}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Profile with coincident frames. -/
def coincidentProfile (wt degree : I → ℕ) (g : GL I (UltraGerm u ℂ)) : Profile u I where
  wt := wt
  act := ⟨degree,g⟩
  dorm := ⟨degree,g⟩

lemma coincidentProfile_degreeSum (wt degree : I → ℕ) (g : GL I (UltraGerm u ℂ)) (a : ℕ → ℝ) :
    (coincidentProfile wt degree g).degreeSum a = ∑ i, ((wt i : ℝ) - degree i) := by
  simp [Profile.degreeSum, coincidentProfile]

variable {K S : LogScale u} {w k : I → ℕ} {g : GL I (UltraGerm u ℂ)}
variable {N : ℕ} {d : WeightScale K}

lemma coincidentProfile_tame (hs : IntermediateScale K S) (hw : ∀ i, w i ≤ N) (hk : ∀ i, k i ≤ N)
    (h : K.log.Guard .sub (d.dress w g)) :
    (coincidentProfile w k g).ScaledTame d S N :=
  ⟨hw, hk, hk, (paired_tame hs hw h).act, h⟩

lemma coincidentProfile_interpolable (hs : IntermediateScale K S) (hw : ∀ i, w i ≤ N) (hk : ∀ i, k i ≤ N)
    (g : DiscPoints ι → GL I (UltraGerm u ℂ))
    (b : HorizontalDisc u I) (hb : b.degree = k)
    (a : GL I (UltraGerm u ℂ)) (ha : K.log.Guard .sub a)
    (h : ∀ z, d.dress w (g z) = a * b.see z) :
    Interpolable d S N (fun z => coincidentProfile w k (g z)) := by
  let C := d.D w * a
  have hC : S.Guard .mild C :=
    (((d.mild_D _).mul ha.toMild).stepUp hs.lower).toMild
  have hA : b.Align C (fun z => (coincidentProfile w k (g z)).act) := by
    refine ⟨fun z => hb.symm,fun z => ?_⟩
    have hc : C * b.see z = g z * d.D w := by
      unfold C
      rw [mul_assoc, ← h, WeightScale.dress, ← mul_assoc, mul_inv_cancel_left]
    change PreservesFlag _ _ ((g z)⁻¹.val * _)
    rw [hc, Units.val_mul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    exact d.keeps _ _
  refine ⟨fun z => ?_, fun _ _ => rfl, ⟨b,C,hC,hA⟩,⟨b,C,fun z => ?_, hA⟩⟩
  · exact coincidentProfile_tame hs hw hk (by rw [h]; exact ha.mul (b.guard _ _))
  · change K.log.Guard .sub ((d.D w)⁻¹ * C)
    rwa [show (d.D w)⁻¹ * C = a from inv_mul_cancel_left _ _]

section
variable {w' k' : J → ℕ} {g' : GL J (UltraGerm u ℂ)} {M : Matrix J I (UltraGerm u ℤ)}

/-- Criterion: integral matrix nearly intertwines the frames via a model arrow
respecting degree exactly; it suffices to check the subpower bound too on the model
(in scaled coordinates). -/
lemma coincidentProfile_arrow_of_model (hs : IntermediateScale K S)
    (hg : K.log.Guard .sub (d.dress w g))
    (hg' : K.log.Guard .sub (d.dress w' g'))
    (Z : Matrix J I (UltraGerm u ℂ))
    (hb : K.log.All .sub (d.turn w w' Z))
    (hz : ∀ i j, k j < k' i → Z i j = 0)
    (herr : K.All .tiny (M.map (glow u) * g.val - g'.val * Z)) :
    (coincidentProfile w k g).ScaledArrow d S (coincidentProfile w' k' g') M := by
  let C := (g')⁻¹.val * M.map (glow u) * g.val
  have ht : K.All .tiny (C - Z) := by
    have H := (hs.poly (d.mild_of_dress _ hg')).rev.toMild.mul_tiny herr
    rwa [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul,
      Matrix.one_mul] at H
  have ha (i j) (hij : k j < k' i) : K.Tiny (C i j) := by
    simpa only [Matrix.sub_apply, hz i j hij, sub_zero] using ht i j
  refine ⟨?_,ha,fun i j hij => ((ha i j hij).toLow.stepDn hs.upper).toLow⟩
  have hC : K.log.All .sub (d.turn w w' C) := by
    have H : K.All .tiny (d.turn w w' (C-Z)) :=
      ((hs.poly (d.mild_D w')).toMild.rev.mul_tiny ht).tiny_mul
        (hs.poly (d.mild_D w)).toMild.val
    have H' : K.log.All .sub (d.turn w w' (C-Z)) :=
      fun i j => (((H i j).toLow.stepDn hs.upper).toLow.stepDn hs.lower).toLow.toSub
    rw [← sub_add_cancel C Z, d.turn_add]
    exact H'.add hb
  have eq : M.map (glow u) = g'.val * C * g⁻¹.val := by
    dsimp only [C]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv,
      Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  change K.log.All .sub (d.turn w w' _)
  rw [eq, d.turn_mul w w' w, d.turn_mul w w' w', ← d.dress_val, ← d.dress_val, d.dress_inv]
  exact (hg'.val.mul hC).mul hg.rev
end

variable {h : GL I (UltraGerm u ℂ)} {M : Matrix I I (UltraGerm u ℤ)}

lemma coincidentProfile_arrow_of_smul (hs : IntermediateScale K S)
    (hg : K.log.Guard .sub (d.dress w g))
    (hh : K.log.Guard .sub (d.dress w h))
    {a : UltraGerm u ℂ} (ha : K.log.Sub a)
    (herr : K.All .tiny (M.map (glow u) * g.val - a • h.val)) :
    (coincidentProfile w k g).ScaledArrow d S (coincidentProfile w k h) M := by
  refine coincidentProfile_arrow_of_model hs hg hh (a • 1) ?_ ?_ ?_
  · rw [d.turn_smul, d.turn_one]
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split
    · rwa [mul_one]
    · rw [mul_zero]
      exact K.log.good_zero
  · intro i j hij
    have ne : i ≠ j := fun he => (ne_of_gt hij) (congrArg k he)
    rw [Matrix.smul_apply, Matrix.one_apply_ne ne, smul_zero]
  · rwa [Matrix.mul_smul, Matrix.mul_one]

lemma coincidentProfile_arrow (hs : IntermediateScale K S)
    (hg : K.log.Guard .sub (d.dress w g))
    (hh : K.log.Guard .sub (d.dress w h))
    (herr : K.All .tiny (M.map (glow u) * g.val - h.val)) :
    (coincidentProfile w k g).ScaledArrow d S (coincidentProfile w k h) M :=
  coincidentProfile_arrow_of_smul hs hg hh K.log.sub_one (by rwa [one_smul])

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
