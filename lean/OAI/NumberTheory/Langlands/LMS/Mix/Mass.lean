module

public import OAI.NumberTheory.Langlands.LMS.Mix.Part
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Mixed mass
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Mix

open scoped Ac

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] [Rows.Mixable C]
  {X Y Z : C} {A B D : Row C} {g : Rows.Grade C}

/-- Summing a function over grades; outside support contributions are
expected to be zero. -/
def total (X : C) (f : Rows.Grade C → ℝ) : ℝ :=
  ∑ g ∈ supp X, f g

theorem total_subset {s : Finset (Rows.Grade C)} (h : supp X ⊆ s)
    {f : Rows.Grade C → ℝ} (hf : ∀ g ∉ supp X, f g = 0) :
    total X f = ∑ g ∈ s, f g :=
  Finset.sum_subset h (fun g _ => hf g)

theorem total_bip {f h k : Rows.Grade C → ℝ} (hf : ∀ g ∉ supp X, f g = 0)
    (hh : ∀ g ∉ supp Y, h g = 0) (hk : ∀ g, k g = f g + h g) :
    total (bip X Y) k = total X f + total Y h := by
  let s := supp (bip X Y)
  rw [total_subset (s := s) (fun _ l => mem_supp_bip.mpr (.inl l)) hf,
    total_subset (s := s) (fun _ l => mem_supp_bip.mpr (.inr l)) hh]
  simp [total, hk, s, Finset.sum_add_distrib]

open Classical in
def weight (X : C) (g : Rows.Grade C) : ℝ :=
  if h : g ∈ supp X then (compRow h).dim else 0

def mass (X : C) := total X (weight X)

theorem weight_off (h : g ∉ supp X) : weight X g = 0 := dite_eq_right h

theorem Part.weight (p : Part g X A) : weight X g = A.dim :=
  (dite_eq_left p.mem).trans ((compPart p.mem).change p).dim_eq

theorem weight_bip (X Y : C) (g) : weight (bip X Y) g = weight X g + weight Y g := by
  rcases cases_part X g with ⟨_, ⟨p⟩⟩ | hx <;>
    rcases cases_part Y g with ⟨_, ⟨q⟩⟩ | hy
  · rw [(p.sum q).weight, p.weight, q.weight, Row.dim_sum]
  · rw [(p.left hy).weight, p.weight, weight_off hy, add_zero]
  · rw [(q.right hx).weight, q.weight, weight_off hx, zero_add]
  · rw [weight_off (by simp [mem_supp_bip, hx, hy]), weight_off hx, weight_off hy, add_zero]

theorem weight_iso (e : IsoA X Y) : weight X = weight Y := by
  funext g
  rcases cases_part X g with ⟨_, ⟨p⟩⟩ | hx
  · rw [p.weight, (p.tr e).weight]
  · rw [weight_off hx, weight_off (by rwa [← supp_iso e])]

theorem weight_pos (h : g ∈ supp X) : 0 < weight X g := by
  rw [(compPart h).weight]
  exact (compRow h).dim_pos

theorem mass_zero (h : IsZeroA X) : mass X = 0 := by simp [mass, total, supp_zero h]

@[simp] theorem mass_row (A : Row C) : mass A.obj = A.dim := by
  simp [mass, total, (Part.self A).weight]

theorem mass_nonneg (X : C) : 0 ≤ mass X := Finset.sum_nonneg fun _ h => (weight_pos h).le

theorem mass_pos : 0 < mass X ↔ ¬ IsZeroA X :=
  ⟨fun h hx => h.ne' (mass_zero hx),
    fun h => Finset.sum_pos (fun _ => weight_pos) (supp_nonempty h)⟩

theorem mass_bip (X Y : C) : mass (bip X Y) = mass X + mass Y :=
  total_bip (fun _ => weight_off) (fun _ => weight_off) (weight_bip X Y)

theorem mass_iso (e : IsoA X Y) : mass X = mass Y := by
  rw [mass, mass, total, total, supp_iso e, weight_iso e]

theorem mass_tensor (X Y : C) : mass (X ⊗ₒ Y) = mass X * mass Y := by
  induction Rows.Mixable.span X with
  | zero h =>
    rw [mass_zero h, zero_mul]
    exact mass_zero ((tRight Y).map_isZero h)
  | row A =>
    induction Rows.Mixable.span Y with
    | zero h =>
      rw [mass_zero h, mul_zero]
      exact mass_zero ((tLeft _).map_isZero h)
    | row B =>
      rw [← Row.obj_mul]
      simp
    | bip _ _ h k =>
      rw [mass_iso (mulAdd ..), mass_bip, h, k, mass_bip, mul_add]
    | iso _ e h =>
      rwa [← mass_iso ((IsoA.refl A.obj).tensor e), ← mass_iso e]
  | bip _ _ h k =>
    rw [mass_iso (addMul ..), mass_bip, h, k, mass_bip, add_mul]
  | iso _ e h =>
    rwa [← mass_iso (e.tensor (IsoA.refl Y)), ← mass_iso e]

theorem mixedData (C : Ac) [Tensor C] [Rows C] [Rows.Mixable C] :
    Nonempty (Rows.MixedData C) :=
  ⟨{
    size := mass
    size_row := mass_row
    size_pos := mass_pos
    size_mul := mass_tensor
    size_bip := mass_bip
    size_iso := mass_iso
  }⟩

open Rows.MixedData

theorem mass_eq_size {C : Ac} [Tensor C] [Rows C] [Rows.MixedData C] (X : C) :
    mass X = size X := by
  induction Rows.Mixable.span X with
  | @zero X h =>
    rw [mass_zero h]
    apply add_left_cancel (a := size X)
    rw [← size_bip X X, size_iso (drop X h), add_zero]
  | row A => rw [mass_row, size_row]
  | bip _ _ h k => rw [mass_bip, size_bip, h, k]
  | iso _ e h => rwa [← mass_iso e, ← size_iso e]

end OAI.NumberTheory.Langlands.LMS.Mix
