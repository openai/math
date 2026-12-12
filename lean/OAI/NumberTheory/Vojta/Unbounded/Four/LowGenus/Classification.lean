module

public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.FirstOrderTest
public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.CubicChart
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.CubicEquation

/-!
# Classification in genus zero and one

Use weak RR and the pole filtration to characterize genus via possible
pole orders at a point. In genus zero we just need a function with a
simple pole. In genus one, this gives functions with double and triple
poles; we invoke `exists_equation` for the construction of a cubic chart.
Also prove the converses: such coordinates determine the genus.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

local notation "C" => algebraMap K F

variable [RiemannRochBounds] [IsCurve F] {O : Place F}

open Finsupp (single)

private theorem lead_iff (n : ℕ) :
    (∃ x, Leading O (n+1) x) ↔
      ell (single O (n:ℤ)) < ell (single O (↑(n+1 : ℕ) : ℤ)) := by
  have eq : single O (n:ℤ) = single O (↑(n+1 : ℕ) : ℤ) - single O 1 := by
    rw [Nat.cast_add, Nat.cast_one, Finsupp.single_add, add_sub_cancel_right]
  rw [eq, ell_jump_iff, Finsupp.single_eq_same]
  exact exists_congr fun x => ⟨fun h => ⟨below_iff.mp h.toBelow, h.ne, h.ord⟩,
    fun ⟨b, ne, ord⟩ => ⟨below_iff.mpr b, ne, ord⟩⟩

private theorem genus_le (g : ℕ) (h : ∀ n ≥ g, ∃ x, Leading O (n+1) x) : genus F ≤ g := by
  have low (n : ℕ) (hn : g ≤ n) : n + 1 ≤ ell (single O (n:ℤ)) + g := by
    induction n, hn using Nat.le_induction with
    | base =>
      have pos : 0 < ell (single O (g:ℤ)) :=
        ell_pos_iff.mpr ⟨1, one_mem_space.mpr
          (Finsupp.single_nonneg.mpr (Int.natCast_nonneg _)), one_ne_zero⟩
      omega
    | succ n hn ih =>
      have := (lead_iff n).mp (h n hn)
      omega
  obtain ⟨m, hm⟩ := rr_high F
  specialize hm (single O (↑(g + m.toNat) : ℤ)) (by rw [deg_single]; omega)
  rw [deg_single] at hm
  have := low (g + m.toNat) (Nat.le_add_right ..)
  omega

public theorem Leading.genus_zero {x : F} (h : Leading O 1 x) : genus F = 0 := by
  refine Nat.eq_zero_of_le_zero (genus_le (O := O) 0 ?_)
  exact fun n _ => ⟨x^(n+1), by simpa using h.pow (n+1)⟩

public theorem exists_line (hg : genus F = 0) (O : Place F) : ∃ x, Leading O 1 x := by
  rw [lead_iff]
  have := ell_genus_zero (D := single O 1) hg (by simp)
  simp at this ⊢
  omega

public theorem CubicChart.leading_term (s : CubicChart O) {n : ℕ} (hn : n ≠ 1) :
    Leading O n (term 1 n s.x s.y) := by
  rw [term, ite_eq_right (by decide : (1:ℕ) ≠ 0)]
  split
  · simpa only [show n/2*2 = n by omega] using s.leading_x.pow (n/2)
  · simpa only [show (n-3)/2*2 + 3 = n by omega] using
      (s.leading_x.pow ((n-3)/2)).mul s.leading_y

public theorem CubicChart.genus_one (s : CubicChart O) : genus F = 1 := by
  have le : genus F ≤ 1 := genus_le (O := O) 1 fun n hn => ⟨_, s.leading_term (by omega)⟩
  by_contra ne
  obtain ⟨x, hx⟩ := exists_line (by omega) O
  exact s.no_simple hx

private theorem no_simple_of_genus_one (hg : genus F = 1) : ¬ ∃ x, Leading O 1 x := by
  rintro ⟨x, hx⟩
  have := hx.genus_zero; omega

private theorem lead_of_genus_one (hg : genus F = 1) (n : ℕ) (hn : 0 < n) :
    ∃ x, Leading O (n+1) x := by
  have one : ell (single O 1) ≤ 1 := by
    have := no_simple_of_genus_one (O := O) hg
    rw [lead_iff] at this
    simpa using this
  have up := deficiency_mono (show single O 1 ≤ single O (n:ℤ) from
    (single_le_divisor (Finsupp.single_nonneg.mpr (Int.natCast_nonneg _))).mpr
      (by rw [Finsupp.single_eq_same]; omega))
  have lo := rr_lower (single O (↑(n+1 : ℕ) : ℤ))
  simp only [deg_single] at up lo
  rw [lead_iff]
  omega

public theorem exists_chart (hg : genus F = 1) (O : Place F) : Nonempty (CubicChart O) := by
  have h1 : ∀ t, Below O 1 t → ∃ c, t = C c := by
    intro t ht
    have drop := ht.drop (fun e => no_simple_of_genus_one hg ⟨t, e⟩)
    obtain ⟨c, rfl⟩ := constant_of_reg drop.reg_all
    exact ⟨c, rfl⟩
  obtain ⟨x, y, a, b, hx, hy, eq, sm⟩ := exists_equation h1
    (lead_of_genus_one hg 1 (by decide)) (lead_of_genus_one hg 2 (by decide))
  exact ⟨⟨a, b, sm, x, y, eq, hx.poles_eq, hy.poles_eq⟩⟩

/-- Provide the low-genus classification interface. -/
public theorem classification : Classification where
  line h O := by
    obtain ⟨x, hx⟩ := exists_line h O
    exact ⟨x, hx.poles_eq⟩
  cubic h O := by
    obtain ⟨s⟩ := exists_chart h O
    exact ⟨s.upgrade⟩

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
