module
public import OAI.NumberTheory.RankCircuits.Freeze.Ward
public import OAI.NumberTheory.RankCircuits.EC.Read
public import OAI.NumberTheory.RankCircuits.Spectral.Color

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace EC.Job
variable {E : Env} (J : Job E)

/-- Coarsened mask multiplier at torsion shift z. -/
def veilGate (c : ℕ) (z x : Grid J.d) : J.K :=
  J.gate 1 z.val.up x * J.gate c (-z.val.up) x

@[simp] theorem veilGate_zero (c : ℕ) (x : Grid J.d) : J.veilGate c 0 x = 1 := by
  rw [veilGate, show (0 : Grid J.d).val.up = 0 from Pt.up_zero]
  simp

private theorem up_main (z : Grid J.d) : pr z.val.up ∈ J.main := by
  rw [pr_up]; exact J.grid_main z

private theorem neg_main (z : Grid J.d) : pr (-z.val.up) ∈ J.main := by
  rw [map_neg]; exact J.main.neg_mem (J.up_main z)

theorem veilGate_ward (c : ℕ) (z x : Grid J.d) :
    J.Ward (2*J.k^4) 0 (J.veilGate c z x) := by
  have h := ((J.gate_stamp 1 (J.up_main z) x).ward).mul
    ((J.gate_stamp c (J.neg_main z) x).ward)
  rw [map_nsmul,pr_up,map_nsmul,map_neg,pr_up,
    E.height_tors ((torsion_of_grid z.prop).nsmul),
    E.height_tors ((torsion_of_grid z.prop).neg.nsmul),zero_add] at h
  rw [two_mul]; exact h

private theorem ratio {c} (h : c ∣ J.d) {w} (m : pr w ∈ J.main) :
    J.Ratio ((c:ℤ)^2) (J.d • w) (J.gate c w) := by
  have p : pr ((J.d/c) • w) ∈ J.main := by
    rw [map_nsmul]; exact J.main.nsmul_mem m _
  have r := (J.lamp_ratio p).pull_nat c
  rw [mul_one, ← mul_smul, Nat.mul_div_cancel' h] at r
  exact r

theorem ratio_veilGate {c} (h : c ∣ J.d) (z : Grid J.d) :
    J.Ratio (1+(c:ℤ)^2) 0 (J.veilGate c z) := by
  have r := (J.ratio (one_dvd _) (J.up_main z)).mul (J.ratio h (J.neg_main z))
  rw [smul_neg, add_neg_cancel,Nat.cast_one,one_pow] at r
  exact r

open Spectral

theorem Ratio.draw {X C : Type*} {n : ℕ} {a : Grid J.d → J.K}
    (h : J.Ratio n 0 a) (s t : X → Grid J.d) (c : X → C) :
    ColoredDraw J c s t n 0 0 0 (a ∘ s) := by
  obtain ⟨w,f,g,hf,hg,r⟩ := h
  rw [add_zero] at hf
  have u (x : X) := r (s x) _ (pr_up _)
  refine ColoredDraw.unary (a:=w) (below_cell.mpr
    ⟨fun x => g (s x).val.up, fun x => (u x).2.1,mem_series_of hg _,?_⟩) _ _
  convert mem_series_of hf (fun x => (s x).val.up) using 1
  ext x : 1
  simp only [Pi.mul_apply, Function.comp_apply,(u x).2.2]
  field_simp [(u x).2.1]

theorem draw_veilGate {X C : Type*} {c} (h : c ∣ J.d)
    (z : Grid J.d) (s t : X → Grid J.d) (r : X → C) :
    ColoredDraw J r s t (1+c^2) 0 0 0 (J.veilGate c z ∘ s) :=
  Ratio.draw J (by push_cast; exact J.ratio_veilGate h z) ..

theorem veilGate_fourier (c) (z : Grid J.d) :
    ∃ f : Grid J.d → J.K, ∀ x, J.veilGate c z x = J.bow x z * f (c • x) := by
  obtain ⟨a,_,h⟩ := J.gate_torsion (y:=0) (by simp) z z.val.up (pr_up _)
  simp only [zero_add,gate_zero,mul_one] at h
  refine ⟨fun y => a * J.lamp ((J.d/c) • (-z.val.up)) y.val, fun x => ?_⟩
  rw [veilGate,h, mul_comm a,mul_assoc]
  rfl

end EC.Job
end OAI.NumberTheory.RankCircuits
