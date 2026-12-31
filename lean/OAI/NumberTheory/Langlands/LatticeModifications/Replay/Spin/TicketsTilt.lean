module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Tickets
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Axes of vertices supply Facet.Tilts -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Fock
open scoped Ac
variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}

open Obstruction

variable {C M : Ac.{0}} [Abel C] [Abel M] [Tensor C] {A : Auditorium C M}
variable {I : Type}


namespace Spin

variable [Fintype I]

private lemma axis_sum (d : Duet P.duo A)
    (ax : I → (R.X 0).Act → ℝ) (ξ) (Y) :
    d.read (atCorner ax ξ) Y = ∑ i, corner ξ i * d.read (ax i) Y := by
  have e : atCorner ax ξ = ∑ i, corner ξ i • ax i := by
    ext; simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,corner,atCorner]
  rw [e]
  simp

private lemma axis (b : Spin h) (d : Duet P.duo A)
    (u : (I → Bool) → h.Index) (ax : I → (R.X 0).Act → ℝ)
    {g : (R.X 0).Act → ℝ} {c δ : ℝ} (cp : 0 < c)
    (ha : ∀ i, P.Good (ax i) (c * δ))
    (hz : ∀ ξ, P.Good (atCorner ax ξ) c)
    (hit : ∀ ξ X, atCorner ax ξ ((h.act (u ξ)).obj X) = g X) :
    (b.facet d u).Tilts (fun X => g X.1) (2*c) δ := by
  intro s sign
  let a := s/(2*c)
  let z i Y := a * d.read (ax i) Y
  have gain (x) : |a| * (c*x) = x/2 := by
    unfold a; rw [abs_div,sign,abs_of_pos (mul_pos (by norm_num) cp)]
    field_simp
  refine ⟨z,?_,?_,?_⟩
  · intro i
    constructor
    · intro _ _ _ _ _ short
      unfold z; rw [d.read_adds (ha i) short,mul_add]
    · intro X Y; unfold z; rw [d.read_act (ha i)]; ring
  · intro Y
    constructor
    · let ξ i := decide (0 ≤ d.read (ax i) Y)
      have v : ∑ i, |d.read (ax i) Y| ≤ c * A.b.mass Y := by
        have h1 := (abs_le.mp (d.read_bound (hz ξ) Y)).2
        rw [axis_sum] at h1
        refine (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)).trans h1
        by_cases e : 0 ≤ d.read (ax i) Y
        · simp [corner,ξ,e,abs_of_nonneg e]
        · simp [corner,ξ,e,abs_of_neg (not_le.mp e)]
      simp only [z,abs_mul]
      rw [←Finset.mul_sum,←gain]
      exact mul_le_mul_of_nonneg_left v (abs_nonneg _)
    · intro i
      rw [show |z i Y| = _ from abs_mul a _]
      refine (mul_le_mul_of_nonneg_left (d.read_bound (ha i) Y) (abs_nonneg _)).trans_eq ?_
      rw [mul_assoc c,gain]
      ring
  · intro ξ X
    have w := d.read_pair (hz ξ) (b.on (u ξ) X)
    rw [axis_sum] at w
    have k := w.trans (hit ξ _)
    have a0 : s * g X.1 / (2*c) = a * g X.1 := by unfold a; ring
    rw [a0,←k,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm ..

lemma vertices (b : Spin h) (d : Duet P.duo A) {Addr : Type}
    {g : Addr → (R.X 0).Act → ℝ} {n : ℕ} {c : ℝ} (cp : 0 < c)
    (v : Vertices P h g n c) :
    ∃ (I : Type) (_ : Fintype I) (u : (I → Bool) → h.Index),
      ∀ l, (b.facet d u).Tilts (fun X => g l X.1) (2*c) (δcube n (Fintype.card I)) := by
  obtain ⟨I,i,z,ax,hz,s⟩ := v
  choose u hu using s
  exact ⟨I,i,u,fun l => axis b d u (z l) cp (ax l) (hz l) (fun ξ => hu ξ l)⟩

end Spin

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
