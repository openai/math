module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MeshMore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Large
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Volley
public import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Marginal bounds for aligned box lenses

Because contact always has density proportional to frequency on a full
rectangular target at alignment, the flavor of rank measure hardly
matters on a miniature log band.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

open Filter _root_.MeasureTheory

def travel (d : Shot) : ℝ :=
  if d.start = .low then d.j * logPrime d.p else -(d.j * logPrime d.p)

def Fit (d : Shot) (x y : Box) : Prop :=
  y.band = x.band.shift (travel d)

namespace Fit
variable {K : Sky} {d : Shot} {x y : Box}

set_option backward.isDefEq.respectTransparency.types false in
lemma flip (h : Fit d x y) : Fit d.flip y x := by
  rw [Fit] at *
  have e : travel d.flip = -(travel d) := by
    simp [travel]; cases d.start <;> simp [Side.flip]
  rw [h, ← FBand.shift_add, e, add_neg_cancel, FBand.shift_zero]


lemma contact (h : Fit d x y) {f : Profile K.G}
    (hf : ∀ᵐ z ∂K.κ, f z ≠ 0 → z.1.toAdd ∈ x.band.region) :
    d.contact K f y.profile = d.factor * y.age * f.moment := by
  apply d.contact_eq_const
  filter_upwards [hf] with z hz hfz k
  have e : (z * d.jump K k).1.toAdd = z.1.toAdd + travel d := by
    unfold travel Shot.jump
    cases d.start <;> simp [Sky.disp,logPrime]
  rw [Box.profile_apply, ite_eq_left]
  unfold Fit at h
  rw [e,h]
  exact ⟨add_lt_add_left (hz hfz).1 _, add_le_add_left (hz hfz).2 _⟩

lemma area (h : Fit d x y) (a b) :
    d.area (box K a x) (box K b y) = d.factor * y.age * x.moment := by
  rw [Shot.area, box_thick, box_thick, h.contact, x.moment_profile]
  exact Eventually.of_forall fun z => (mem_box K a x).mp


lemma moment_slope {f g : Profile K.G} (a : Arc)
    (hfg : f.toFun ≤ᵐ[K.κ] g.toFun)
    (hg : ∀ᵐ z ∂K.κ, g z ≠ 0 → z.1.toAdd ∈ a.region) :
    g.moment - f.moment ≤ a.upper * (g.mass - f.mass) := by
  rw [Profile.moment_eq_mass_weight, Profile.moment_eq_mass_weight]
  unfold Profile.mass
  rw [← integral_sub (g.weight 1).integrable (f.weight 1).integrable,
    ← integral_sub g.integrable f.integrable, ← integral_const_mul]
  apply integral_mono_ae ((g.weight 1).integrable.sub (f.weight 1).integrable)
    ((g.integrable.sub f.integrable).const_mul _)
  filter_upwards [hfg,hg] with z hfz hgz
  simp only [Pi.sub_apply, Profile.weight_apply, one_mul]
  rw [← mul_sub]
  by_cases hz : g z = 0
  · have hz' : f z = 0 := le_antisymm (hfz.trans hz.le) (f.nonneg_apply z)
    simp [hz,hz']
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hgz hz).2) (sub_nonneg.mpr hfz)

variable {S : Static} {F : Surface K S} {a : Side} {A : Alphabet}

lemma occ (law : F.SlotLaw) (u : (F.slot (box K a x)).Cut A) :
    ∀ᵐ z ∂K.κ, F.occ u z ≠ 0 → z.1.toAdd ∈ x.band.region := by
  have he := law.occ_reduce (box K a x) (⊤ : F.board.Cut A)
  rw [Beam.cut_top] at he
  filter_upwards [he,law.occ_mono (le_top (a := u))] with z he hu hz
  apply (mem_box K a x).mp
  exact right_ne_zero_of_mul (he ▸ ne_of_gt ((lt_of_le_of_ne (Profile.nonneg_apply _ _) hz.symm).trans_le hu))


lemma slope (law : F.SlotLaw) {u v : (F.slot (box K a x)).Cut A}
    (huv : u ≤ v) :
    (F.occ v).moment - (F.occ u).moment ≤
      x.moment * (Real.exp x.band.len * (rk v - rk u)) := by
  have pos := sub_nonneg.mpr (rk_mono huv)
  have he := congrArg₂ (· - ·) (law.len_eq v) (law.len_eq u)
  unfold Surface.len at he
  rw [← mul_sub] at he
  cases a with
  | low =>
    rw [box_low_mass] at he
    apply (moment_slope _ (law.occ_mono huv) (occ law v)).trans
    change _ = (F.occ v).mass - (F.occ u).mass at he
    rw [← he, ← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ pos
    rw [upper_eq]
    unfold Box.mass Box.moment
    have h := mul_le_mul_of_nonneg_left (lower_len x.band)
      (mul_pos (Real.exp_pos x.band.len) x.pos).le
    linarith
  | high =>
    rw [box_high_mass] at he
    exact he.ge.trans <| mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left pos (Real.one_le_exp x.band.len_pos.le)) x.moment_pos.le

lemma left (h : Fit d x y) (law : F.Sound)
    {b} (on : d.On (box K a x) (box K b y)) (A) :
    RankBound (@(F.left d (box K a x) (box K b y)).cut A) (Real.exp x.band.len) := by
  intro u v huv
  have e := congrArg₂ (· - ·) (law.area_left on v) (law.area_left on u)
  rw [box_thick,h.contact (occ law.toSlotLaw v), h.contact (occ law.toSlotLaw u),
    ← mul_sub, ← mul_sub, h.area, mul_assoc] at e
  have e' := mul_left_cancel₀ (mul_pos d.factor_pos y.pos).ne' e
  exact le_of_mul_le_mul_left (e'.le.trans (slope law.toSlotLaw huv)) x.moment_pos

lemma right (h : Fit d x y) (law : F.Sound)
    {b} (on : d.On (box K a x) (box K b y)) (A) :
    RankBound (@(F.right d (box K a x) (box K b y)).cut A) (Real.exp x.band.len) := by
  have e := h.flip.left law on.flip A
  unfold Surface.left at e
  rw [law.lens_flip,h,FBand.shift_len] at e
  exact e

end Fit

namespace Volley.Concentric
variable {v : Volley} (hv : v.Concentric)
include hv

lemma fit {j} (hj : 1 ≤ j) (hu : j ≤ v.n) :
    Fit (v.shot j) v.center (v.target j) := by
  rw [Fit,hv.align hj hu]
  congr 1
  unfold pitch travel shot
  cases v.reach <;> simp [Side.flip]

lemma area (K) {j} (hj : 1 ≤ j) (hu : j ≤ v.n) :
    (v.shot j).area (v.start K) (v.remote K j) = v.area j := by
  cases h : v.reach
  · rw [← Shot.area_flip,start,remote,(hv.fit hj hu).flip.area]
    simp [Volley.area,band,h,Shot.factor,shot,Box.moment,logPrime]
    ring
  · rw [start,remote,(hv.fit hj hu).area]
    simp [Volley.area,band,h,Shot.factor,shot,Box.moment,logPrime]
    ring

end Volley.Concentric
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
