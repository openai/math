module
public import OAI.NumberTheory.Langlands.LatticeModifications.Surface
public import Mathlib.Analysis.Convex.Function
import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Mid
import OAI.NumberTheory.Langlands.LatticeModifications.Convex
import Mathlib.Tactic.Linarith

/-!
Arithmetic consequence of a link interpolation chord, on the
pressure surface (paper 4 `ct:bounds`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

variable {X A : Type*}

/-- Chord condition on a fee path from a baseline. -/
structure Bend [Preorder A] (P : Surface X A) (D : Set X)
    (f : ℝ → X → ℝ) (T : ℝ) : Prop where
  base : ∀ ⦃t⦄, 0 ≤ t → t ≤ T → ∀ x ∈ D, f 0 x ≤ f t x
  chord : ∀ ⦃r t s : ℝ⦄, 0 ≤ r → r < t → t < s → s ≤ T →
    ∀ ⦃h : ℝ⦄, 0 ≤ h → ∀ ⦃z⦄, P.Covers z D (f r) →
      P.Covers z D (fun x => f s x - h) →
      P.Covers z D (fun x => f t x - (t-r)/(s-r)*h)

namespace Bend

variable {D : Set X} {f : ℝ → X → ℝ} {T : ℝ}

theorem nest [Preorder A] {P : Surface X A} (b : Bend P D f T)
    {t s} (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ T)
    {z} (h : P.Covers z D (f s)) : P.Covers z D (f t) := by
  have p := h.down (b.base (ht.trans hts) hs)
  rcases ht.eq_or_lt with rfl | ht
  · exact p
  rcases hts.eq_or_lt with rfl | ts
  · exact h
  simpa only [mul_zero, sub_zero] using b.chord le_rfl ht ts hs
    (le_refl (0:ℝ)) p (by simpa only [sub_zero])

variable [Lattice A] [Ranked A] [Lowers A] {P : Surface X A}

/-- Pressure along the depth path is convex. -/
theorem convex (b : Bend P D f T) (e : ℝ → A)
    (forms : ∀ t ∈ Set.Icc 0 T, P.Forms (e t) D (f t))
    (bound : ∀ t ∈ Set.Ioo 0 T, ∃ c, ∀ x ∈ D, f t x ≤ c)
    (boost : ∀ t ∈ Set.Ioo 0 T, ∃ a : ℝ, 0 < a ∧
      ∃ w, P.Forms w D (fun x => f t x + a))
    (z : A) :
    ConvexOn ℝ (Set.Icc 0 T) (fun t => gap (e t) z) := by
  have ord : MonotoneOn e (Set.Icc 0 T) := fun _ ht _ hs le =>
    (forms _ ht).le (b.nest ht.1 le hs.2 (forms _ hs).covers)
  refine convexOn_of_monotone_midpoint (convex_Icc ..) ?_ ?_
  · exact fun _ ht _ hs le => gap_mono_left (ord ht hs le) _
  intro r t s hr ht hs rs mid
  rcases rs.eq_or_lt with rfl | rs
  · simp [show t = r by linarith]
  have rt : r < t := by linarith
  have ts : t < s := by linarith
  have interior : t ∈ Set.Ioo 0 T := ⟨hr.1.trans_lt rt, ts.trans_le hs.2⟩
  have m : 2 * gap (e t) (e r ⊔ z) ≤ gap (e s) (e r ⊔ z) := by
    apply mid_gap
    · intro u hu
      apply ((forms _ ht).lower hu).le
      have pu := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hu
      have d := b.chord hr.1 rt ts hs.2 pu
        ((forms _ hr).covers.up (le_sup_of_le_right le_sup_left))
        (((forms _ hs).lower pu).covers.up le_sup_left)
        (z := lower (2*u) (e s) ⊔ (e r ⊔ z))
      have hratio : (t-r)/(s-r) = 1/2 := (div_eq_iff (sub_pos.mpr rs).ne').mpr (by linarith)
      simpa only [hratio, show 1/(2:ℝ)*(2*u) = u by ring] using d
    · obtain ⟨c,hc⟩ := bound _ interior
      refine ⟨max c 0, ((forms _ ht).lower (le_max_right _ _)).le (P.covers_free ?_)⟩
      exact fun x hx => sub_nonpos.mpr ((hc x hx).trans (le_max_left ..))
    · obtain ⟨a,ha,w,hw⟩ := boost _ interior
      exact ⟨w,a,ha,(forms _ ht).eq (by simpa using hw.lower ha.le)⟩
  have aux (y : A) (hy : e r ≤ y) :
      gap y (e r ⊔ z) = gap y z - gap (e r) z := by
    rw [gap_eq, gap_eq, gap_eq, ← sup_assoc, sup_eq_left.mpr hy]
    ring
  rw [aux _ (ord hr ht rt.le), aux _ (ord hr hs rs.le)] at m
  linarith

end Bend
end OAI.NumberTheory.Langlands.LatticeModifications.Bay
