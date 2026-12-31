module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusCapsule
public import OAI.CategoryTheory.Langlands.ReductionTail

/-!
# Making a book from a capsule

One choice is needed, the viewport (pressure scale and its huge window);
given that choice the book and its realization are canonical.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Ac

variable {I : Type*} {U : UFrame I}

namespace Viewport

def reindex {J : Type*} {V : UFrame J} (v : Viewport U) (f : V.Reindex U) : Viewport V where
  width := v.width ∘ f
  width_pos _ := v.width_pos _
  W := v.W ∘ f
  W_pos _ := v.W_pos _
  wide H := f.tendsto.eventually (v.wide H)

/-- Using countable incompleteness, choose a viewport with the given width. -/
def ofWidth (U : UFrame I) [U.CI] (w : I → ℝ) (hw : ∀ i, 0 < w i) : Viewport U where
  width := w
  width_pos := hw
  W i := w i * ((UFrame.CI.exists_tendsto U).choose i + 1)
  W_pos i := mul_pos (hw i) (by positivity)
  wide H := by
    obtain ⟨n, hn⟩ := exists_nat_gt H
    filter_upwards [((UFrame.CI.exists_tendsto U).choose_spec.eventually
      (eventually_ge_atTop n))] with i hi
    apply mul_le_mul_of_nonneg_left _ (hw i).le
    apply le_trans hn.le
    exact_mod_cast Nat.le_succ_of_le hi

def one (U : UFrame I) [U.CI] : Viewport U := ofWidth U (fun _ => 1) (fun _ => one_pos)

end Viewport

namespace Capsule

open CategoryTheory.Langlands

variable [GenericKit.{0}] {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type*} (c : Capsule C sites)

def item (v : Viewport U) (i) (x : sites i) (h : ℝ) : Sb (c.bus v i) :=
  genTail (v.W i) (v.width i * h) (c.cut i x)

def book (hv : c.Valid U) (v : Viewport U) : SaleBook (c.sound v) (c.bus v) sites where
  mass i _ := c.mass i
  mass_pos i _ := c.mass_pos i
  mass_lb := .of_forall fun i => ⟨_, c.mass_pos i, fun _ => le_rfl⟩
  mass_le := hv.mass_le.imp fun _ hk => hk.mono fun _ h _ => h
  item := c.item v
  item_free i x _ hh := genTail_nonpos _ (mul_nonpos_of_nonneg_of_nonpos (v.width_pos i).le hh) _
  item_lower H := by
    filter_upwards [v.wide H] with i hi x h t hh ht
    have le := mul_le_mul_of_nonneg_left hh (v.width_pos i).le
    unfold item
    rw [lower_genTail (le.trans hi) (by exact mul_nonneg (v.width_pos i).le ht), mul_sub]
  item_cost H := by
    obtain ⟨k, hk⟩ := hv.cut_le
    refine ⟨max H 0 * k, ?_⟩
    filter_upwards [v.wide H, hk] with i hi hcost x
    rw [item, rk_genTail_of_le hi]
    refine (mul_le_mul_of_nonneg_left (hcost x) (le_max_right ..)).trans_eq ?_
    rw [← mul_zero (v.width i), ← mul_max_of_nonneg _ _ (v.width_pos i).le,
      mul_zero]
    ring

variable (hv : c.Valid U) (v : Viewport U)

lemma book_item (i) (x : sites i) (h : ℝ) :
    (c.book hv v).item i x h = genTail (v.W i) (v.width i * h) (c.cut i x) := rfl

@[simp] lemma book_load (i) (x : sites i) :
    (c.book hv v).load i x = c.mass i / c.unit i := rfl

@[simp] lemma book_mass (i) (x : sites i) : (c.book hv v).mass i x = c.mass i := rfl

lemma writes_iff (s) :
    (c.book hv v).Writes s ↔
      ∃ k, ∀ᶠ i in U.f, ∃ l : Finset (sites i),
        (∀ x, ⟨i, x⟩ ∈ s → x ∈ l) ∧ l.card * c.mass i ≤ k * c.unit i := by
  simp only [SaleBook.Writes, book_load, Finset.sum_const, nsmul_eq_mul,
    ← mul_div_assoc, div_le_iff₀ (c.unit_pos _)]

end Capsule

end OAI.NumberTheory.Langlands.LatticeModifications
