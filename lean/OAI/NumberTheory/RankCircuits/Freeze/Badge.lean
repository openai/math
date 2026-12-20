module

public import OAI.NumberTheory.RankCircuits.Freeze.Climb
public import OAI.NumberTheory.RankCircuits.Freeze.Swell

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Square

variable {z : Archive}


@[internal,trop_unfold] def Jet (j : ℤˢ) :=
  |(j:ℝˢ)| ≤ shearBase * Q 26000000

namespace Torch

variable (T : Torch z)

@[internal] def badgeAt (r : ℕˢ) (j : ℤˢ) : Wave z.E :=
  mark r (j • T.y)

@[internal] def badge (j : ℤˢ) := T.badgeAt T.c j

@[internal] def badgeWith (j : ℤˢ) (t : KeysPad z.E) : Wave z.E :=
  mark T.c (j • T.y + padLift t)

theorem flag_badge (k : Steps z) (i) : T.flag k i = T.badge (k i) := T.flag_apply ..

theorem flagWith_badge (k : Steps z) (t : Spins z) (i) :
    T.flagWith k t i = T.badgeWith (k i) (t i) := T.flagWith_apply ..

@[internal] def baseHeat : ℝˢ := baseDensity z.E T.level ver

@[internal] def heat (r : ℕˢ) := T.baseHeat * (r:ℝˢ)^2

@[scoped trop_trigger baseHeat] theorem heat_eq : T.baseHeat = baseDensity z.E T.level ver := rfl

@[scoped trop_trigger heat] theorem heat_unfold (r : ℕˢ) : T.heat r = T.baseHeat * (r:ℝˢ)^2 := rfl

theorem heat_c : T.heat T.c = T.eta := rfl

/-- Coarsenings allowed for arbitrary Jet labels. -/
@[internal] def High (r : ℕˢ) := T.c ∣ r ∧ r ∣ masterN z.E

theorem high : T.High T.c := ⟨by standardize; exact dvd_refl _,T.c_dvd⟩

@[internal] def billAt (r : ℕˢ) (j : ℤˢ) := ticket z.E T.level r j

theorem billAt_formula (r : ℕˢ) (j : ℤˢ) :
    T.billAt r j = (rank z.E * ((j:ℝˢ)/shearBase)^2 / T.heat r) * (1+1/S) := by
  have wp : 0 < pencilWidth := by trop
  rw [billAt,ticket_eq,labelCost,div_pow,(ySpan_spec ..).2,heat,heat_eq]
  field_simp

attribute [scoped trop_trigger billAt] billAt_formula

theorem billAt_c (j) : T.billAt T.c j = T.stub j := rfl

variable {r : ℕˢ} {j : ℤˢ}

theorem badgeAt_watch (h : T.High r) (j : ℤˢ) :
    Watch (T.billAt r j) (T.badgeAt r j) := watch_mark_ticket _ h.2 j

theorem badge_watch (j : ℤˢ) : Watch (T.stub j) (T.badge j) := T.badgeAt_watch T.high j

theorem badgeWith_watch (j : ℤˢ) (t : KeysPad z.E) : Watch (T.stub j) (T.badgeWith j t) :=
  watch_mark_pad _ T.c_dvd j t

variable {T}

@[scoped trop_trigger High] theorem High.c_le (h : T.High r) : (T.c:ℝˢ) ≤ r := rung_le h.1 h.2

theorem High.bill_le (h : T.High r) (s : Jet j) : T.billAt r j ≤ breeze := by
  rw [billAt_formula]
  trop [h.c_le,T.heat_c,T.heat_eq, levelPrice_bound z.E T.level ver]

theorem High.buoy (h : T.High r) (s : Jet j) : Buoy (T.badgeAt r j) :=
  .watch (T.badgeAt_watch h j) (by trop [h.bill_le s,(T.badgeAt_watch h j).nonneg])


theorem High.batten (h : T.High r) (s : Jet j) : Batten r (j • T.y) := by
  refine ⟨T.y_good.zsmul _,fun i => ?_⟩
  have w := (abs_le.mp (labels_height_single z.E T.level h.2 i j)).2
  rw [show (j • T.y) i = j • labels z.E T.level i by unfold y; standardize; rfl]
  rw [labelCost] at w
  trop [h.c_le,T.heat_c,T.heat_eq, levelPrice_bound z.E T.level ver]

variable (T)

/-- Pick a coarsening to target limited heat ≥eta. -/
@[internal] def select (x : ℝˢ) : ℕˢ := encode z.E T.baseHeat x

theorem select_limited {x : ℝˢ} (lo : T.eta ≤ x) (hi : x ≼ 1) :
    T.High (T.select x) ∧ T.heat (T.select x) ≤ x ∧
      x < T.heat (T.select x) * primeBase z.E ^ 2 := by
  obtain ⟨u,b⟩ := encode_spec z.E (base := T.baseHeat) (target := x)
    (by trop [T.heat_eq]) (by trop [T.heat_eq])
  have d := encode_dvd z.E T.baseHeat x
  suffices s : (T.c : ℝˢ) ≤ T.select x from ⟨⟨dvd_of_le z.E T.c_dvd d s,d⟩,u,b⟩
  -- if select smaller, c differs by at least factor ℓ.
  by_contra! e
  have ca := T.c_dvd
  have da : T.select x ∣ masterN z.E := d
  have r : (T.select x : ℝˢ) * primeBase z.E ≤ T.c := by
    standardize with e ca da
    obtain ⟨i,_,e1⟩ := (Nat.dvd_prime_pow z.E.ell.prop).mp ca
    obtain ⟨j,_,e2⟩ := (Nat.dvd_prime_pow z.E.ell.prop).mp da
    rw [e1,e2] at e ⊢
    have ji := (pow_lt_pow_iff_right₀ z.E.ell.prop.one_lt).mp (Nat.cast_lt.mp e)
    rw [← Nat.cast_mul,← pow_succ]
    exact Nat.cast_le.mpr ((pow_le_pow_iff_right₀ z.E.ell.prop.one_lt).mpr ji)
  rw [mul_assoc,← mul_pow] at b
  rw [← T.heat_c,T.heat_unfold] at lo
  have nn : 0 ≤ (T.select x : ℝˢ) * primeBase z.E := by standardize; positivity
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn r 2) (by trop [T.heat_eq])).not_gt
    (lt_of_le_of_lt lo b)

theorem select_spec {x : ℝˢ} (lo : T.eta ≤ x) (hi : x ≤ 1) :
    T.High (T.select x) ∧ T.heat (T.select x) ≤ x ∧
      x < T.heat (T.select x) * primeBase z.E ^ 2 :=
  T.select_limited lo (by trop)

end Torch
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
