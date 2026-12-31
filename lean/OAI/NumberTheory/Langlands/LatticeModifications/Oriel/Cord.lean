module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Sky
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.High
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stencil

/-! # Sunny edge of a rig -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open Filter Lab Supply Flight

variable {F : Face} {w : PIT.Qty}

lemma sunny_zero {a : ℚ} (ha : 0 < a) (p : Sunny F w) : XP.Live F a w 0 := by
  have nn (i) : 0 ≤ w i := by
    by_cases m : i ∈ F
    · exact (p.2 i m).le
    · exact (p.1 i m).ge
  have pos r (h : r ∈ F.slots) : ∃ k, 0 < w (r,k) := by
    obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp h
    exact ⟨_,p.2 i m⟩
  exact ⟨⟨p.1,nn,pos⟩,le_rfl,mul_nonneg ha.le (Finset.sum_nonneg fun i _ => nn i)⟩

variable {σ ι : Type} [Fintype σ]

lemma stencil_mono (s : Stencil σ ι) (high : Tendsto s.label atTop atTop) :
    Monotone s.mat := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (high.eventually (eventually_ge_atTop 0))
  intro x y e i
  by_contra! h
  let z := s.mat (y - x) i
  have nz : z < 0 := by
    unfold z
    rw [map_sub,Pi.sub_apply]; exact sub_neg.mpr h

  obtain ⟨t,g⟩ := exists_gt (max (s.label b i / -z) 0)
  obtain ⟨lo,p⟩ := max_lt_iff.mp g
  have u := (div_lt_iff₀ (neg_pos.mpr nz)).mp lo
  have f : b ≤ b + t • (y-x) :=
    le_add_of_nonneg_right (fun j => mul_nonneg p.le (sub_nonneg.mpr (e j)))
  apply not_lt_of_ge (hb _ f i)
  change (s.origin + _) i < 0
  rw [map_add,map_smul, ← add_assoc,Pi.add_apply]
  change s.label b i + t * z < 0
  rw [mul_neg] at u
  exact (lt_neg_iff_add_neg).mp u

open Topology

lemma sunny_step (s : Stencil σ F) (high : Tendsto s.label atTop atTop)
    (p : Sunny F w) :
    ∃ l, Sky.Left l ∧ ∀ x, l ≤ x → Sunny F (w + F.extend (s.mat x)) := by
  let dir : σ → ℚ := fun _ => -1
  have tiny (i : F) :
      ∀ᶠ t : ℚ in 𝓝[>] 0, 0 < w i + t * s.mat dir i := by
    have h : ContinuousAt (fun t => w i + t * s.mat dir i) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact h.continuousWithinAt.eventually (lt_mem_nhds (by simpa using p.2 i i.2))
  have := eventually_all.mpr tiny
  obtain ⟨t,h,p'⟩ := (this.and (self_mem_nhdsWithin (α := ℚ))).exists
  refine ⟨t • dir,fun _ => mul_neg_of_pos_of_neg p' (neg_neg_of_pos zero_lt_one),?_⟩
  intro x le
  have g := stencil_mono s high le
  rw [map_smul] at g
  refine ⟨fun i m => ?_, fun i m => ?_⟩
  · rw [Pi.add_apply, Face.extend_apply,dite_eq_right m,p.1 i m,add_zero]
  · rw [Pi.add_apply, Face.extend_apply,dite_eq_left m]
    exact (h ⟨i,m⟩).trans_le (add_le_add le_rfl (g _))

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
