module

public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Tooth
public import OAI.NumberTheory.RankCircuits.Rectangle.SlotOrder

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth ScaleSeq Stairs HX HX.Obj
set_option synthInstance.maxSize 4096

namespace Slot

variable (s : Slot)

/-- Prefix by thickness fraction r. Intended for 0<r≤1. -/
@[internal] def thin (r : ℝˢ) : Slot :=
  if h : 0 < r ∧ r ≤ 1 then Slot.mk s.I (r*s.t) (by trop) s.b_le else s

@[simp] lemma thin_I (r) : (s.thin r).I = s.I := by unfold thin; split <;> simp

lemma thin_le (r) : s.thin r ≤ s := by
  unfold thin; split
  · rw [le_def, I_mk,t_mk,HB.subset]
    exact ⟨⟨le_rfl,le_rfl⟩, mul_le_of_le_one_left (by trop) (by trop)⟩
  · exact le_rfl

@[simp] lemma thin_one : s.thin 1 = s := by
  refine Slot.ext (thin_I ..) ?_
  simp [thin]

variable {r q : ℝˢ} (hr : StairFrac r)
include hr

lemma thin_t : (s.thin r).t = r*s.t := by
  rw [thin,dite_eq_left (by trop),t_mk]

lemma thin_mu : (s.thin r).mu = r*s.mu := by
  simp only [mu,ell,s.thin_t hr,thin_I,mul_assoc]

lemma thin_nu : (s.thin r).nu = r*s.nu := by
  simp only [nu,a,b,s.thin_t hr,thin_I,mul_assoc]

lemma thin_mono (hq : StairFrac q) (h : r ≤ q) : s.thin r ≤ s.thin q := by
  rw [le_def, thin_I, thin_I, HB.subset, thin_t s hr, thin_t s hq]
  exact ⟨⟨le_rfl,le_rfl⟩,mul_le_mul_of_nonneg_right h (by trop)⟩

lemma res_thin {G : Scale} (m : G.Mod s.mu) :
    G.res (s.thin r).mu = G.res r * G.res s.mu := by
  rw [s.thin_mu hr]
  exact Scale.res_mul (by trop) m

variable {s}
omit hr

lemma thin_both {u : Slot} (le : s ≤ u) (r) : s.thin r ≤ u.thin r := by
  unfold thin; split
  · rw [le_def] at le
    rw [le_def,I_mk,I_mk,t_mk,t_mk]
    exact ⟨le.1,mul_le_mul_of_nonneg_left le.2 (by trop)⟩
  · exact le

end Slot

end OAI.NumberTheory.RankCircuits.Square
