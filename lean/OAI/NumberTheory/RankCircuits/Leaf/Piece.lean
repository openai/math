module

public import OAI.NumberTheory.RankCircuits.Ramp.Glacier

/-! Rounding a GL motion: modular calculus per shear. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf
open NSA Growth ScaleSeq Igneous
open scoped Rack
open Ramp MatTrop
namespace Ice
set_option synthInstance.maxSize 4096
variable {E : EC.Env} {n : ℕˢ} {F G H : Shape}

@[internal] def dif (x y : Marks E) : Marks E := ★(x-y)

@[internal] def sd (n : ℕˢ) := markSD (stamp n)

@[scoped trop_trigger sd] theorem sd_range (n : ℕˢ) : expU 1023 ≤ sd n ∧ sd n ≤ expU 1024 :=
  markSD_window _ (by trop [stamp_bounds n]) (by trop [stamp_bounds n])

theorem dim : (hcard Marker : ℝˢ) = m := by
  rw [← markerCount_cast]
  standardize; simp

@[internal] def Wrapped (x : Marks E) (v : MVec) := ∀ i, Wrap (x i) (v i)

@[internal] def jump (n : ℕˢ) (x y : Marks E) :=
  (sd n)⁻¹ • unwind (dif y x)

/-- Scaled approximate tangent, through glacierS. -/
def Drift (n : ℕˢ) (x y : Marks E) (v : MVec) : Prop :=
  glacierS.Mod (hvnorm v) ∧
  ∃ r : MVec, glacierS.Tiny (hvnorm r) ∧ Wrapped (dif y x) (sd n • (v+r))

@[internal] def cost (F : Shape) (n : ℕˢ) (x y : Marks E) : ℝˢ :=
  massQuad F (jump n x y)

variable {x y x' y' : Marks E} {v w : MVec}

theorem Drift.sub (h : Drift n x y v) (h' : Drift n x' y' w) :
    Drift n (dif x x') (dif y y') (v-w) := by
  obtain ⟨a,r,b,c⟩ := h
  obtain ⟨d,s,e,f⟩ := h'
  refine ⟨by trop,r-s,by trop,?_⟩
  standardize with c f
  rw [sub_add_sub_comm, smul_sub, sub_sub_sub_comm]
  exact fun i => (c i).sub (f i)


theorem mix_sub (F : Shape) (v w : MVec) :
    hmvec (hm F) (v-w) = hmvec (hm F) v - hmvec (hm F) w := by
  standardize; exact Matrix.mulVec_sub ..

theorem mix_neg (F : Shape) (v : MVec) :
    hmvec (hm F) (-v) = -hmvec (hm F) v := by
  standardize; exact Matrix.mulVec_neg ..

theorem untangle (F : Shape) (v : MVec) : hmvec (hm F⁻¹) (hmvec (hm F) v) = v := by
  rw [← hmvec_mul, ← hm_mul, inv_mul_cancel, hm_one]
  standardize; simp

theorem untangle' (F : Shape) (v : MVec) : hmvec (hm F) (hmvec (hm F⁻¹) v) = v := by
  simpa using untangle F⁻¹ v

theorem drift_cost (f : NSA.Mild glacierS F) (h : glacierS.Mod (cost F n x y)) :
    Drift n x y (jump n x y) := by
  unfold cost massQuad at h
  constructor
  · rw [← untangle F (jump ..)]
    trop
  · refine ⟨0,by trop,?_⟩
    have p : sd n ≠ 0 := by trop
    standardize with p
    rw [add_zero, smul_inv_smul₀ p]
    exact fun _ => covers_lift _

private theorem norm_lip (v w : MVec) :
    |hvnorm (v+w) - hvnorm v| ≤ hvnorm w := by
  have q := hvnorm_sub (v+w) w
  rw [add_sub_cancel_right] at q
  cash [hvnorm_add v w]


theorem Drift.cost_near (h : Drift n x y v) (f : NSA.Mild glacierS F) :
    cost F n x y =ₐ[glacierS.v] massQuad F v := by
  obtain ⟨a,r,b,c⟩ := h
  have p : sd n ≠ 0 := by trop
  have j : jump n x y = v+r := by
    rw [jump,unwind_small c (by trop)]
    standardize with p
    exact inv_smul_smul₀ p _
  rw [cost, massQuad, massQuad, j,
    show hmvec (hm F) (v+r) = hmvec (hm F) v + hmvec (hm F) r by
      standardize; exact Matrix.mulVec_add .., AlmostEq, sq_sub_sq]
  trop [norm_lip (hmvec (hm F) v) (hmvec (hm F) r)]

/-- Away from wrap walls. -/
@[internal] def Interior (x : Marks E) :=
  ∀ i, |unwind x i| ≤ master E / 2 - expU 2000

private theorem interior_diff (hx : Interior x)
    (hw : Wrapped (dif y x) v) (hv : hvnorm v < expU 2000) :
    unwind y - unwind x = v := by
  apply sub_eq_iff_eq_add.mpr; apply arr_ext; intro i
  have c : Wrap (y i) ((v + unwind x) i) := by
    standardize with hw
    simpa using (hw i).add (covers_lift (x i))
  rw [show unwind y i = center (y i) by standardize; rfl]
  apply c.small
  rw [show (v + unwind x) i = v i + unwind x i by standardize; rfl,master_cast]
  exact lt_of_le_of_lt (abs_add_le ..) (by cash only [entry_le_hvnorm v i,hv,hx i])

/-- Integer-rounded linear motion. -/
@[internal] def whirl (F : Shape) (x : Marks E) : Marks E :=
  ★[u := hmvec (hm F) (unwind x)](fun i => ⌊u i⌋)

private theorem whirl_close (F : Shape) (x : Marks E) :
    ∃ r : MVec, glacierS.Mod (hvnorm r) ∧ Wrapped (whirl F x) (hmvec (hm F) (unwind x) + r) := by
  obtain ⟨r,b,c⟩ : ∃ r : MVec, (∀ i, |r i| ≤ 1) ∧
      Wrapped (whirl F x) (hmvec (hm F) (unwind x) + r) := by
    unfold whirl
    standardize
    generalize Matrix.mulVec F.val _ = u
    refine ⟨fun i => ⌊u i⌋ - u i,fun i => ?_,fun i => ⟨_,rfl,?_⟩⟩
    · cash [Int.floor_le (u i),Int.lt_floor_add_one (u i)]
    · simp
  exact ⟨r, by trop [hvnorm_bound r zero_le_one b,dim],c⟩


theorem Drift.whirl (h : Drift n x y v) (hx : Interior x)
    (f : NSA.Mild glacierS F) :
    Drift n (Ice.whirl F x) (Ice.whirl F y) (hmvec (hm F) v) := by
  obtain ⟨a,r,b,c⟩ := h
  have d := interior_diff hx c (by trop)
  obtain ⟨s,e,j⟩ := whirl_close F x
  obtain ⟨t,k,l⟩ := whirl_close F y
  refine ⟨by trop, hmvec (hm F) r + (sd n)⁻¹ • (t-s), by trop,?_⟩
  have p : sd n ≠ 0 := by trop
  standardize with d j l p
  rw [← add_assoc, smul_add, smul_inv_smul₀ p, ← Matrix.mulVec_add,
    ← Matrix.mulVec_smul, ← d, Matrix.mulVec_sub, ← add_sub_add_comm]
  exact fun i => (l i).sub (j i)

end Ice
end OAI.NumberTheory.RankCircuits.Leaf
