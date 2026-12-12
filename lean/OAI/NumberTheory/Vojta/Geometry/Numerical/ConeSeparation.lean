module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Order.Zorn

/-!
# Separating additive maps

We use a simple ordered-group form of Hahn-Banach. For a commutative group
with a submonoid of nonnegatives and a positive order unit, one can separate
any non-order-unit by a nonnegative additive functional into the reals. Here
order unit means having cofinal natural multiples (no positivity required).
-/

public section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Separation

variable {G : Type*} [AddCommGroup G]

open Set

/-- A consistent submonoid extends to one giving a total comparison. -/
private theorem total
    (C : AddSubmonoid G) (consistent : G → Prop)
    (hc : ∀ {a b}, ¬ consistent a → ¬ consistent b → ¬ consistent (a + b))
    (hC : ∀ a ∈ C, consistent a) :
    ∃ D : AddSubmonoid G, C ≤ D ∧ (∀ a ∈ D, consistent a) ∧
      ∀ a, a ∈ D ∨ -a ∈ D := by
  let good := {D : AddSubmonoid G | ∀ a ∈ D, consistent a}
  obtain ⟨D, hCD, hD, hmax⟩ := zorn_le_nonempty₀ good (by
    intro t ht chain y hy
    refine ⟨sSup t, ?_, fun _ hz => le_sSup hz⟩
    intro a ha
    obtain ⟨d, hd, ha⟩ :=
      (AddSubmonoid.mem_sSup_of_directedOn ⟨_, hy⟩ chain.directedOn).mp ha
    exact ht hd a ha) C hC
  refine ⟨D, hCD, hD, fun a => ?_⟩
  by_contra! he
  have aux {b : G} (hb : b ∉ D) :
      ∃ d ∈ D, ∃ n : ℕ, 0 < n ∧ ¬consistent (d + n • b) := by
    by_contra! hx
    have hE : D ⊔ AddSubmonoid.closure {b} ∈ good := by
      intro c h
      obtain ⟨d, hd, z, hz, rfl⟩ := AddSubmonoid.mem_sup.mp h
      obtain ⟨_ | n, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hz
      · simpa using hD d hd
      · exact hx d hd _ (Nat.succ_pos _)
    exact hb ((sup_le_iff.mp (hmax hE le_sup_left)).2
      (AddSubmonoid.subset_closure rfl))
  obtain ⟨d, hd, n, hn, hc₁⟩ := aux he.1
  obtain ⟨d', hd', m, hm, hc₂⟩ := aux he.2
  have scale {b : G} {l : ℕ} (h : ¬consistent b) (hl : 0 < l) : ¬consistent (l • b) := by
    induction l, hl using Nat.le_induction with
    | base => simpa
    | succ l _ ih => rw [succ_nsmul]; exact hc ih h
  apply hc (scale hc₁ hm) (scale hc₂ hn)
  rw [smul_add, smul_add, add_add_add_comm, smul_neg, smul_neg, smul_comm n m,
    add_neg_cancel, add_zero]
  exact hD _ (D.add_mem (D.nsmul_mem hd _) (D.nsmul_mem hd' _))

/-- A consistent family of lower bounds on all elements admits a common additive
majorant (feasibility form). -/
theorem lower_bounds (P : G → ℝ → Prop) (zip : P 0 0)
    (add : ∀ {x y r s}, P x r → P y s → P (x+y) (r+s))
    (all : ∀ x, ∃ r, P x r) (consistent : ∀ r, P 0 r → r ≤ 0) :
    ∃ d : G →+ ℝ, ∀ x r, P x r → r ≤ d x := by
  let C : AddSubmonoid (G × ℝ) :=
    ⟨⟨{t | P t.1 t.2}, fun a b => add a b⟩, zip⟩
  obtain ⟨D, hCD, hD, hor⟩ := total C (fun t => t.1 = 0 → t.2 ≤ 0)
    (by
      intro a b ha hb
      push Not at *
      exact ⟨show a.1 + b.1 = 0 by rw [ha.1, hb.1, add_zero], add_pos ha.2 hb.2⟩)
    (by rintro ⟨x, r⟩ h e; change x = 0 at e; subst x; exact consistent r h)
  let s (x : G) := {r | (x, r) ∈ D}
  let f (x : G) := sSup (s x)
  have ne x : (s x).Nonempty := (all x).imp fun _ hr => hCD hr
  have opp {x r t} (hr : r ∈ s x) (ht : t ∈ s (-x)) : r+t ≤ 0 :=
    hD _ (D.add_mem hr ht) (add_neg_cancel x)
  have bd x : BddAbove (s x) := by
    obtain ⟨t, ht⟩ := ne (-x)
    exact ⟨-t, fun _ hr => le_neg_iff_add_nonpos_right.mpr (opp hr ht)⟩
  have zero : f 0 = 0 :=
    (csSup_le (ne 0) (fun _ hr => hD _ hr rfl)).antisymm
      (le_csSup (bd _) (show (0, 0) ∈ D from D.zero_mem))
  have super x y : f x + f y ≤ f (x+y) :=
    le_sub_iff_add_le.mp <| csSup_le (ne x) fun _ hr =>
      le_sub_iff_add_le.mpr <| le_sub_iff_add_le'.mp <| csSup_le (ne y) fun _ ht =>
        le_sub_iff_add_le'.mpr <| le_csSup (bd _) (D.add_mem hr ht)
  have opp' x : -f (-x) ≤ f x := by
    refine le_of_forall_gt_imp_ge_of_dense ?_
    intro r hr
    have hx := hor (x, r)
    exact neg_le.mpr <| le_csSup (bd _) (hx.resolve_left fun h =>
      hr.not_ge (le_csSup (bd _) h))
  have add' x y : f (x+y) = f x + f y := by
    refine le_antisymm ?_ (super x y)
    calc
      _ ≤ f x + -f (-y) := by
        rw [← sub_eq_add_neg, le_sub_iff_add_le]
        simpa using super (x+y) (-y)
      _ ≤ _ := by gcongr; exact opp' y
  exact ⟨⟨⟨f, zero⟩, add'⟩, fun x r h => le_csSup (bd x) (hCD h)⟩

/-- Separate `x` from the order units (using `u` to normalize).
In the application `u` is a positive order unit. The hypotheses here use
a sign choice in `outside`: no natural multiple of x dominates a strictly
positive multiple of u, even though integer multiples of u are cofinal. -/
theorem separate (C : G → Prop) (zero : C 0)
    (add : ∀ {a b}, C a → C b → C (a+b)) (u x : G)
    (cofinal : ∀ a, ∃ z : ℤ, C (a - z • u))
    (outside : ∀ (z : ℤ), 0 < z → ∀ m : ℕ, ¬C (m • x - z • u)) :
    ∃ d : G →+ ℝ, d u = 1 ∧ d x ≤ 0 ∧ ∀ a, C a → 0 ≤ d a := by
  let P (a : G) (r : ℝ) := ∃ z : ℤ, (z : ℝ) = r ∧ ∃ m : ℕ, C (a + m • x - z • u)
  obtain ⟨d, hd⟩ := lower_bounds P
    ⟨0, by simp, 0, by simpa⟩ (by
      rintro a b _ _ ⟨z, rfl, m, ha⟩ ⟨w, rfl, n, hb⟩
      refine ⟨z+w, by simp, m+n, ?_⟩
      rw [add_smul, add_smul, add_add_add_comm, ← sub_add_sub_comm]
      exact add ha hb)
    (by intro a; obtain ⟨z, h⟩ := cofinal a; exact ⟨z, z, rfl, 0, by simpa⟩)
    (by
      rintro _ ⟨z, rfl, m, h⟩
      have hz : z ≤ 0 := le_of_not_gt fun hz => outside z hz m (by simpa using h)
      exact_mod_cast hz)
  have lo := hd u 1 ⟨1, by simp, 0, by simpa⟩
  have hi := hd (-u) (-1) ⟨-1, by simp, 0, by simpa⟩
  have hx := hd (-x) 0 ⟨0, by simp, 1, by simpa⟩
  exact ⟨d, le_antisymm (by simpa using hi) lo, by simpa using hx,
    fun a ha => hd a 0 ⟨0, by simp, 0, by simpa⟩⟩

end Separation
end OAI.NumberTheory.Vojta.Geometry.Numerical
