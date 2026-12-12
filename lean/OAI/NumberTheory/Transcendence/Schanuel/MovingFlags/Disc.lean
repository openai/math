module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Weights
public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Veronese

/-!
# Horizontal discs of moving flags

A pair of horizontal discs of automorphisms presents a family of active and dormant flags up
to changes of adapted bases. The active change of basis may grow at the specialization scale.
The dormant change of basis satisfies subpower bounds in weight coordinates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Specialization Matrix

open Topology Metric
open scoped Matrix.Norms.Operator

/-- Disk-index sequences. -/
abbrev DiscPoints (ι : Type*) := ι → closedBall (0 : ℂ) 1

def still (ι : Type*) : DiscPoints ι := fun _ => ⟨0, mem_closedBall_self zero_le_one⟩

variable {ι : Type*}

structure HorizontalDisc (u : Ultrafilter ι) (I : Type*) [Fintype I] [DecidableEq I] where
  degree : I → ℕ
  spin : ι → ℂ → GL I ℂ
  tiny : Interpolation.ShrinkingDisk u (fun j => (degree j : ℤ)) (fun i z => (spin i z).val)

variable {u : Ultrafilter ι} {I : Type*} [Fintype I] [DecidableEq I]
variable {K S : LogScale u}

namespace HorizontalDisc

variable (b : HorizontalDisc u I)

/-- Evaluate at a moving point of the disk. -/
def see (z : DiscPoints ι) : GL I (UltraGerm u ℂ) :=
  linearGerm u (fun i => b.spin i (z i))

lemma see_val (z : DiscPoints ι) :
    (b.see z).val = matrixGerm u (fun i => (b.spin i (z i)).val) := rfl

lemma guard (r : LogScale u) (z : DiscPoints ι) : r.Guard .sub (b.see z) := by
  have aux {a : ι → Matrix I I ℂ} (h : Tendsto a u (𝓝 1)) :
      r.All .sub (matrixGerm u a) := by
    intro i j
    have ht : Tendsto (fun k => a k i j) u (𝓝 ((1 : Matrix I I ℂ) i j)) :=
      (continuous_apply_apply _ _).continuousAt.tendsto.comp h
    exact r.sub_of_bounded _ (ht.norm.eventually (ge_mem_nhds (lt_add_one _)))
  refine ⟨aux (b.tiny.tendsto z), aux ?_⟩
  simpa only [← Matrix.coe_units_inv] using b.tiny.tendsto_inv z

lemma tiny_one (e : I → ℕ) :
    Interpolation.ShrinkingDisk (u : Filter ι) (fun j => (e j : ℤ))
      (fun (_ : ι) (_ : ℂ) => (1 : Matrix I I ℂ)) where
  horiz := .of_forall fun _ => {
    hol := analyticOnNhd_const
    step := fun z _ => by
      erw [deriv_const z (1 : Matrix I I ℂ), Matrix.mul_zero]
      exact ShiftHomog.zero
  }
  small ε h := .of_forall fun _ z _ => by
    rw [sub_self, norm_zero]
    exact h.le

/-- No motion. -/
def calm (u : Ultrafilter ι) (e : I → ℕ) : HorizontalDisc u I where
  degree := e
  spin _ _ := 1
  tiny := tiny_one _

lemma see_calm (e : I → ℕ) (z : DiscPoints ι) : (calm u e).see z = 1 :=
  map_one (linearGerm _)

/-- The move in basis C is compatible with these frames. -/
structure Align (C : GL I (UltraGerm u ℂ)) (F : DiscPoints ι → Frame I (UltraGerm u ℂ)) : Prop where
  degree : ∀ z, (F z).degree = b.degree
  coor : ∀ z, PreservesFlag b.degree b.degree ((F z).coor * (C * b.see z).val)

end HorizontalDisc

/-- A disk family of profiles varying by horizontal motions. -/
structure Interpolable (d : WeightScale K) (S : LogScale u) (N : ℕ) (X : DiscPoints ι → Profile u I) : Prop where
  tame : ∀ z, (X z).ScaledTame d S N
  wt : ∀ z z', (X z).wt = (X z').wt
  act : ∃ (b : HorizontalDisc u I) (C : GL I (UltraGerm u ℂ)), S.Guard .mild C ∧
    b.Align C (fun z => (X z).act)
  dorm : ∃ (b : HorizontalDisc u I) (C : GL I (UltraGerm u ℂ)),
    (∀ z, K.log.Guard .sub ((d.D (X z).wt)⁻¹ * C)) ∧
    b.Align C (fun z => (X z).dorm)

variable {d : WeightScale K} {N : ℕ} {X : DiscPoints ι → Profile u I}

lemma Interpolable.swing (h : Interpolable d S N X) (e : WeightScale K) : Interpolable e S N X where
  tame z := (h.tame z).swing e
  wt := h.wt
  act := h.act
  dorm := by
    obtain ⟨b,C,hC,hb⟩ := h.dorm
    refine ⟨b,C,fun z => ?_,hb⟩
    simpa only [mul_assoc, mul_inv_cancel_left] using
      (e.cmp_D d (X z).wt).mul (hC z)

lemma WeightScale.keeps (d : WeightScale K) (w e : I → ℕ) :
    PreservesFlag e e (d.D w).val := by
  intro i j hij
  have h : i ≠ j := by
    rintro rfl
    beta_reduce at hij
    omega
  rw [WeightScale.D, beam_val, diagonal_apply_ne _ h]

lemma Interpolable.stationaryDorm
    (ht : ∀ z, (X z).ScaledTame d S N)
    (hw : ∀ z z', (X z).wt = (X z').wt)
    (hd : ∀ z z', (X z).dorm = (X z').dorm)
    (b : HorizontalDisc u I) (C : GL I (UltraGerm u ℂ)) (hC : S.Guard .mild C)
    (ha : b.Align C (fun z => (X z).act)) :
    Interpolable d S N X where
  tame := ht
  wt := hw
  act := ⟨b,C,hC,ha⟩
  dorm := by
    let z₀ := still ι
    refine ⟨HorizontalDisc.calm u (X z₀).dorm.degree, (X z₀).dorm.basis * d.D (X z₀).wt,
      fun z => ?_,⟨fun z => ?_,fun z => ?_⟩⟩
    · rw [hw z z₀, ← mul_assoc]
      exact (ht z₀).dorm
    · rw [hd z z₀]
      rfl
    · rw [hd z z₀, HorizontalDisc.see_calm, mul_one, Units.val_mul, ← Matrix.mul_assoc]
      rw [show (X z₀).dorm.coor * (X z₀).dorm.basis.val = 1 from Units.inv_mul _,
        Matrix.one_mul]
      exact d.keeps _ _

/-- Special case of profiles, two coincident frames with degree equal to weight. -/
def paired (w : I → ℕ) (g : GL I (UltraGerm u ℂ)) : Profile u I where
  wt := w
  act := ⟨w,g⟩
  dorm := ⟨w,g⟩

lemma paired_degreeSum (w : I → ℕ) (g : GL I (UltraGerm u ℂ)) (a : ℕ → ℝ) :
    (paired w g).degreeSum a = 0 := by
  simp [Profile.degreeSum, paired]

lemma paired_tame (hs : IntermediateScale K S) {w : I → ℕ} {g : GL I (UltraGerm u ℂ)}
    (hw : ∀ i, w i ≤ N) (h : K.log.Guard .sub (d.dress w g)) :
    (paired w g).ScaledTame d S N :=
  ⟨hw, hw, hw, ((d.mild_of_dress _ h).stepUp hs.lower).toMild, h⟩

/-- Paired interpolation criterion in scaled coordinates. -/
lemma Interpolable.paired (hs : IntermediateScale K S) (w : I → ℕ) (hw : ∀ i, w i ≤ N)
    (g : DiscPoints ι → GL I (UltraGerm u ℂ))
    (b : HorizontalDisc u I) (hb : b.degree = w)
    (a : GL I (UltraGerm u ℂ)) (ha : K.log.Guard .sub a)
    (h : ∀ z, d.dress w (g z) = a * b.see z) :
    Interpolable d S N (fun z => paired w (g z)) := by
  let C := d.D w * a
  have hC : S.Guard .mild C :=
    (((d.mild_D _).mul ha.toMild).stepUp hs.lower).toMild
  have hA : b.Align C (fun z => (MovingFlags.paired w (g z)).act) := by
    refine ⟨fun z => hb.symm,fun z => ?_⟩
    have hc : C * b.see z = g z * d.D w := by
      unfold C
      rw [mul_assoc, ← h, WeightScale.dress, ← mul_assoc, mul_inv_cancel_left]
    change PreservesFlag _ _ ((g z)⁻¹.val * _)
    rw [hc, Units.val_mul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    exact d.keeps _ _
  refine ⟨fun z => ?_, fun _ _ => rfl, ⟨b,C,hC,hA⟩,⟨b,C,fun z => ?_, hA⟩⟩
  · exact paired_tame hs hw (by rw [h]; exact ha.mul (b.guard _ _))
  · change K.log.Guard .sub ((d.D w)⁻¹ * C)
    rwa [show (d.D w)⁻¹ * C = a from inv_mul_cancel_left _ _]

lemma IntermediateScale.poly {a : GL I (UltraGerm u ℂ)}
    (h : IntermediateScale K S) (ha : K.log.Guard .mild a) :
    K.Guard .sub a :=
  (ha.stepUp h.lower).toMild.stepUp h.upper

variable {w : I → ℕ} {g h : GL I (UltraGerm u ℂ)} {M : Matrix I I (UltraGerm u ℤ)}

lemma paired_arrow (hs : IntermediateScale K S)
    (hg : K.log.Guard .sub (d.dress w g))
    (hh : K.log.Guard .sub (d.dress w h))
    (herr : K.All .tiny (M.map (glow u) * g.val - h.val)) :
    (paired w g).ScaledArrow d S (paired w h) M := by
  have ht := (hs.poly (d.mild_of_dress _ hh)).rev.toMild.mul_tiny herr
  rw [Matrix.mul_sub, Units.inv_mul, ← Matrix.mul_assoc] at ht
  have ha (i j : I) (hij : w j < w i) :
      K.Tiny ((h⁻¹.val * M.map (glow u) * g.val) i j) := by
    have ne : i ≠ j := fun he => (ne_of_gt hij) (congrArg w he)
    simpa only [Matrix.sub_apply, Matrix.one_apply_ne ne, sub_zero] using ht i j
  refine ⟨?_,ha,fun i j hij => (((ha i j hij).toLow).stepDn hs.upper).toLow⟩
  have hp := (hs.poly (d.mild_D w)).toMild
  have h₀ : K.All .tiny (d.turn w w (M.map (glow u) * g.val - h.val)) :=
    (hp.rev.mul_tiny herr).tiny_mul hp.val
  have h₁ : K.log.All .sub (d.turn w w (M.map (glow u) * g.val - h.val)) :=
    fun i j => (((h₀ i j).toLow.stepDn hs.upper).toLow.stepDn hs.lower).toLow.toSub
  have h₂ : K.log.All .sub (d.turn w w (M.map (glow u) * g.val)) := by
    rw [← sub_add_cancel (M.map (glow u) * g.val) h.val, WeightScale.turn_add]
    exact h₁.add hh.val
  rw [d.turn_mul w w w, ← d.dress_val] at h₂
  have := h₂.mul hg.rev
  rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this
  exact this

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
