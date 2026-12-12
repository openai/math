module

public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Sys
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import Mathlib.GroupTheory.Solvable
import OAI.NumberTheory.Transcendence.Groups.Group.Image
import Mathlib.Tactic.NoncommRing

/-! # Solvability of triangular comparison groups -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Matrix Groups

variable {n : Type} [DecidableEq n] [Fintype n]

section

lemma TMatrix.triangular_mt (p : TMatrix n) {g : GL n ℂ} (hg : g ∈ p.toSys.mt id) :
    ∃ x : ℂˣ, TriDeg p.deg x.val g.val := by
  let S : Subgroup (ℂˣ × GL n ℂ) := {
    carrier := {y | TriDeg p.deg y.1.val y.2.val}
    one_mem' := TriDeg.one
    mul_mem' := fun x y => TriDeg.mul x y
    inv_mem' := by
      intro y hy
      change TriDeg p.deg (y.1⁻¹).val (y.2⁻¹).val
      rw [Units.val_inv_eq_inv_val]
      exact TriDeg.inv hy y.1.ne_zero }
  have hS : ZClosed (S : Set (ℂˣ × GL n ℂ)) := by
    refine zClosed_setOf_forall (fun i => zClosed_setOf_forall (fun j =>
      zClosed_setOf_forall fun _ => ?_))
    split_ifs
    · simp_rw [← Units.val_zpow_eq_zpow_val]
      apply Regular.zClosed_eq <;> fun_prop
    · apply Regular.zClosed_eq <;> fun_prop
  let H := S.map (MonoidHom.snd ..)
  have mem (a) : a ∈ H ↔ ∃ x : ℂˣ, TriDeg p.deg x.val a.val := by
    constructor
    · rintro ⟨⟨x,b⟩,h,rfl⟩
      exact ⟨x,h⟩
    · rintro ⟨x,h⟩
      exact ⟨(x,a),h,rfl⟩
  refine (mem _).mp (p.toSys.mt_minimal id (G := H) (hS.map regular_snd) ?_ ?_ hg)
  · intro σ _ a ha
    obtain ⟨x,h⟩ := (mem _).mp ha
    exact (mem _).mpr ⟨Units.map σ.toRingHom.toMonoidHom x, h.map σ.toRingHom⟩
  · intro t
    rw [id_eq,p.toSys_T]
    exact H.mul_mem (H.mul_mem
      (H.inv_mem ((mem _).mpr ⟨tatePeriodUnit,p.triangular⟩))
      ((mem _).mpr ⟨_,TriDeg.grade _⟩))
      ((mem _).mpr ⟨tatePeriodUnit,p.triangular⟩)

end

theorem solvable_tri (d : n → ℤ) (H : Subgroup (GL n ℂ))
    (tri : ∀ g : H, ∃ x : ℂˣ, TriDeg d x.val g.val.val) : Group.IsSolvable H := by
  have base (g : H) : ShiftGE d d 0 g.val.val := (tri g).choose_spec.ge
  let F (k : ℤ) : Subgroup H := {
    carrier := {g | ShiftGE d d k (g.val.val - 1)}
    one_mem' := by
      change ShiftGE d d k ((1 : Matrix n n ℂ) - 1)
      rw [sub_self]; exact .zero
    mul_mem' := by
      intro g h (hg : ShiftGE d d k (g.val.val - 1)) (hh : ShiftGE d d k (h.val.val - 1))
      simpa only [sub_mul, one_mul, sub_add_sub_cancel] using! (hg.mul_zero (base h)).add hh
    inv_mem' := by
      intro g (hg : ShiftGE d d k (g.val.val - 1))
      have h := ShiftGE.zero.sub (hg.mul_zero (base g⁻¹))
      rw [sub_mul, Subgroup.coe_inv, Units.mul_inv, one_mul, zero_sub, neg_sub] at h
      exact h }
  have first : derivedSeries H (0+1) ≤ F 1 := by
    rw [derivedSeries_succ]
    refine Subgroup.commutator_le.mpr (fun g _ h _ => ?_)
    obtain ⟨x,hx⟩ := tri g
    obtain ⟨y,hy⟩ := tri h
    have := ((hx.mul hy).mul (hx.inv x.ne_zero)).mul (hy.inv y.ne_zero)
    rw [mul_comm (x.val), mul_assoc y.val, mul_inv_cancel₀ x.ne_zero, mul_one,
      mul_inv_cancel₀ y.ne_zero] at this
    exact this.sub_one
  have le (k : ℕ) : derivedSeries H (k+1) ≤ F (k+1) := by
    induction k with
    | zero => simpa using first
    | succ k ih =>
      rw [derivedSeries_succ]
      refine Subgroup.commutator_le.mpr (fun g hg h hh => ?_)
      have x : ShiftGE d d (k+1) (g.val.val - 1) := ih hg
      have y : ShiftGE d d (k+1) (h.val.val - 1) := ih hh
      have s : ShiftGE d d ((k.succ : ℤ) + 1) (g.val.val*h.val.val - h.val.val*g.val.val) := by
        convert! ((x.mul y).sub (y.mul x)).down (b := (k.succ : ℤ) + 1) (by omega) using 1
        noncomm_ring
      have := (s.mul_zero (base g⁻¹)).mul_zero (base h⁻¹)
      rw [sub_mul, sub_mul, Subgroup.coe_inv, Subgroup.coe_inv, mul_assoc h.val.val,
        Units.mul_inv, mul_one, Units.mul_inv] at this
      exact this
  obtain ⟨b,hb⟩ := (Set.finite_range (fun p : n × n => d p.1 - d p.2)).bddAbove
  refine ⟨b.toNat + 1, bot_unique (fun g hg => ?_)⟩
  rw [Subgroup.mem_bot]
  refine Subtype.ext (Units.ext (sub_eq_zero.mp (Matrix.ext fun i j => ?_)))
  exact le _ hg ((hb (Set.mem_range_self (i,j))).trans_lt (by omega))

lemma TMatrix.solvable_mt (p : TMatrix n) : Group.IsSolvable (p.toSys.mt id) :=
  solvable_tri p.deg _ (fun g => p.triangular_mt g.property)

end OAI.NumberTheory.Transcendence.MixedTate
