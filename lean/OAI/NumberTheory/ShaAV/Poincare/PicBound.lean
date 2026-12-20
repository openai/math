module

public import OAI.NumberTheory.ShaAV.Line.Pull
public import OAI.NumberTheory.ShaAV.AV.Group
import OAI.NumberTheory.ShaAV.Line.Unique
import OAI.NumberTheory.ShaAV.Poincare.Character
import OAI.NumberTheory.ShaAV.Poincare.SquareRoot

/-!
# A Picard group bound

For an isogeny of AVs, the number of line classes of order dividing two becoming
trivial on pullback is at most the size of the kernel. Use the characters of the
kernel from translation of trivializations. The order condition is a convenience
so only elementary descent (of square roots) is needed.
-/

public section

namespace SAV.PV.Line

variable {X Y : PV} {L : X.Line} {s t : X → ℂ}

theorem ratio_const (hs : s ∈ L.Γ) (ht : L.Unit t) (hX : X.Irred) (x y : X) :
    s x / t x = s y / t y := by
  have h := div_mem hs ht.mem ht.ne
  rw [div_self'] at h
  exact eq_of_mem_one h hX x y

variable {φ : Y → X}

/-- Descent of a trivialization, given the line is trivial. -/
theorem unit_of_comp_trivial (hY : Y.Irred) (r : Y.Reg X φ)
    (hsur : Function.Surjective φ) (hs : (Y.pull X φ L).Unit (s ∘ φ)) (h : X.cls L = 1) :
    L.Unit s := by
  obtain ⟨t, ht⟩ := cls_eq_one_iff.mp h
  obtain ⟨y⟩ := hY.toNonempty
  let a := s (φ y) / t (φ y)
  have ha : a ≠ 0 := div_ne_zero (hs.ne y) (ht.ne _)
  have : s = a • t := by
    funext x
    obtain ⟨z, rfl⟩ := hsur x
    exact (div_eq_iff (ht.ne _)).mp (ratio_const hs.mem (ht.comp r) hY z y)
  rw [this]
  exact ht.smul ha

/-- Descent of a trivialization, given the square is trivial. -/
theorem unit_of_comp_sq (hY : Y.Irred) (r : Y.Reg X φ)
    (hsur : Function.Surjective φ) (hs : (Y.pull X φ L).Unit (s ∘ φ))
    (h : X.cls L ^ 2 = 1) : L.Unit s := by
  rw [← map_pow] at h
  have hsq : (L ^ 2).Unit (s ^ 2) :=
    unit_of_comp_trivial hY r hsur ((hs.pow 2).cast (map_pow ..).symm) h
  have hne (x : X) : s x ≠ 0 := (hsur x).elim fun y e ↦ e ▸ hs.ne y
  refine ⟨fun x ↦ ?_, hne⟩
  obtain ⟨u, hu, hux⟩ := L.exists_frame x
  rw [hu.test hux]
  apply regAt_of_sq_of_comp r hsur (div_ne_zero (hne _) hux)
  · rw [div_pow]
    exact ((hu.pow 2).test (pow_ne_zero 2 hux)).mp (hsq.regAt x)
  · rintro y rfl
    exact ((hu.comp r).test hux).mp (hs.regAt y)

end SAV.PV.Line

namespace SAV.AV

open PV

theorem pic_bound {X Y : AV} (φ : Y →+ X) (r : Y.Reg X φ)
    (hsur : Function.Surjective φ) (hk : Finite φ.ker)
    {I : Type*} (L : I → X.Line) (hi : Function.Injective (X.cls ∘ L))
    (hsq : ∀ i, X.cls (L i) ^ 2 = 1) (h : ∀ i, Y.cls (Y.pull X φ (L i)) = 1) :
    Finite I ∧ Nat.card I ≤ Nat.card φ.ker := by
  choose s hs using fun i ↦ cls_eq_one_iff.mp (h i)
  refine card_le_card_ker_of_separated φ hk s (fun i ↦ (hs i).ne) ?_ ?_
  · intro i x y hy
    have hy' : ⇑φ ∘ (· + y) = φ := by
      funext z
      rw [Function.comp_apply, map_add, hy, add_zero]
    have hu := (hs i).comp (Y.reg_add_right y)
    rw [← pull_comp r (Y.reg_add_right y), hy'] at hu
    simpa only [Function.comp_apply, zero_add] using
      Line.ratio_const hu.mem (hs i) Y.irred x 0
  · intro i j t e
    apply hi
    refine cls_eq_iff.mpr ⟨t, Line.unit_of_comp_sq Y.irred r hsur ?_ ?_⟩
    · rw [map_div, e]
      exact (hs i).div (hs j)
    · rw [map_div, div_pow, hsq, hsq, div_one]

end SAV.AV
