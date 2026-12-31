module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FrameOps
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Profiles

/-!
# Affine-rate query pieces

A pilot profile `u` describes the ray slope of an affine function with
radial term. Equivalently, `radius x * u x.1 - s` is an affine function
(in plane coordinate **and** radius) with intercept `-s`. In queries
we arrange s strictly positive, and put a cutoff on radius.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Analysis.Langlands.Square Filter Set

def Pilot (u : Profile) : Prop :=
  ∃ (b : ℝ) (L : ℂ →L[ℝ] ℝ), ∀ a, u a = b + L (dir a)

/-- Window excess temperature, on raw radius at most R. -/
def blade (R : ℝ) (u : Profile) (s : ℝ) : Image :=
  {x | radius x ≤ R}.indicator fun x => max (u x.1 - s / radius x) 0

/-- Bounds permitting width log q. -/
structure Permit (R : ℝ) (u : Profile) (M q s : ℝ) : Prop where
  rpos : 0 < R
  pilot : Pilot u
  pos : 0 < M
  le : ∀ a ∈ arc, u a ≤ M
  one : 1 ≤ q
  score : M * (R / q) ≤ s

def slabBand (R q : ℝ) := Icc (- Real.log R) (-Real.log R + Real.log q)

variable {u v : Profile} {R M q s : ℝ}

lemma Pilot.tap (hu : Pilot u) : IsTap u := by
  obtain ⟨b,L,e⟩ := hu
  convert IsTap.aff (fun i => L (axis (i+1))) (fun i => b + L (axis i)) using 1
  ext ⟨i,t⟩
  rw [e, dir_eq, map_add,map_smul]
  simp only [smul_eq_mul]
  ring

lemma Pilot.const (b : ℝ) : Pilot (fun _ => b) := ⟨b,0,by simp⟩

lemma Pilot.add (hu : Pilot u) (hv : Pilot v) : Pilot (u + v) := by
  obtain ⟨b,L,e⟩ := hu
  obtain ⟨c,L',e'⟩ := hv
  exact ⟨b+c,L+L', fun a => by rw [Pi.add_apply,e,e',add_apply]; ring⟩

lemma Pilot.smul (hu : Pilot u) (c : ℝ) : Pilot (c • u) := by
  obtain ⟨b,L,e⟩ := hu
  exact ⟨c*b,c • L, fun a => by simp [e,mul_add]⟩

lemma narrow_slabBand (R q : ℝ) : Narrow (Real.log q) (slabBand R q) :=
  ⟨_,Subset.rfl⟩

lemma slabBand_iff {x : Xi} (hR : 0 < R) (hq : 0 < q) :
    x.2 ∈ slabBand R q ↔ radius x ≤ R ∧ R/q ≤ radius x := by
  rw [slabBand,mem_Icc,radius,← Real.le_log_iff_exp_le hR,
      ← Real.log_le_iff_le_exp (div_pos hR hq), Real.log_div hR.ne' hq.ne']
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

lemma blade_nonneg (R u s) (x) : 0 ≤ blade R u s x :=
  Set.indicator_nonneg (fun _ _ => le_max_right ..) x

lemma blade_apply (u s) {x} (hx : radius x ≤ R) : blade R u s x = max (u x.1 - s / radius x) 0 :=
  by simp [blade,hx]

lemma blade_zero (u s) {x} (hx : ¬ radius x ≤ R) : blade R u s x = 0 :=
  by simp [blade,hx]

namespace Permit

open Analysis.Langlands

variable (h : Permit R u M q s)
include h

lemma qpos : 0 < q := lt_of_lt_of_le zero_lt_one h.one

lemma spos : 0 < s := lt_of_lt_of_le (mul_pos h.pos (div_pos h.rpos h.qpos)) h.score

lemma cover (x : Xi) (hx : x.1 ∈ arc) (hn : blade R u s x ≠ 0) :
    Square.radius x ≤ R ∧ R/q ≤ Square.radius x := by
  have hr : Square.radius x ≤ R := by by_contra e; exact hn (blade_zero _ _ e)
  refine ⟨hr,?_⟩
  by_contra! e
  apply hn
  rw [blade_apply _ _ hr,max_eq_right (sub_nonpos.mpr _)]
  exact (le_div_iff₀ (radius_pos x)).mpr ((mul_le_mul (h.le _ hx) e.le
    (radius_pos x).le h.pos.le).trans h.score)

lemma band : InBand (blade R u s) (slabBand R q) := by
  filter_upwards [ae_rays] with x hx hn
  exact (slabBand_iff h.rpos h.qpos).mpr (h.cover _ (arcOpen_subset_arc hx) hn)
lemma bound (x : Xi) (hx : x.1 ∈ arc) : blade R u s x ≤ M := by
  by_cases e : radius x ≤ R
  · rw [blade_apply _ _ e]
    exact max_le ((sub_le_self _ (div_nonneg h.spos.le (radius_pos x).le)).trans
      (h.le _ hx)) h.pos.le
  rw [blade_zero _ _ e]
  exact h.pos.le

lemma top : TopLE (blade R u s) M :=
  ae_rays.mono fun _ hx => h.bound _ (arcOpen_subset_arc hx)

lemma mask : Mask (blade R u s) (slabBand R q) := by
  apply mask_of_topLE (narrow_slabBand ..) _ (Eventually.of_forall (blade_nonneg R u s)) h.top h.band
  exact (((h.pilot.tap.continuous.comp continuous_fst).measurable.sub
    (measurable_const.div continuous_radius.measurable)).max measurable_const).indicator
    (measurableSet_le continuous_radius.measurable measurable_const)
    |>.aemeasurable

lemma energy : EnergyLE (blade R u s) (M*R) := by
  filter_upwards [h.top] with x hx
  by_cases e : radius x ≤ R
  · rw [mul_comm M]
    exact mul_le_mul e hx (blade_nonneg ..) h.rpos.le
  rw [blade_zero _ _ e,mul_zero]
  exact mul_nonneg h.pos.le h.rpos.le

lemma mono {t} (e : s ≤ t) : Permit R u M q t :=
  { h with score := h.score.trans e }

end Permit

end OAI.NumberTheory.Langlands.WeightMonodromy.MT

