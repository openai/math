module

public import OAI.NumberTheory.Langlands.OCRealization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree

/-!
TwistLaw preserves infima.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

variable {s : Scale} {R : Arith} {F : LField}

open Arith

/-- Preservation of infima follows from the modular degree identity. -/
theorem TwistLaw.inf {t : Divisor s F → R.Twist} (k : TwistLaw t) (m n) :
    IsGLB {(t m).form, (t n).form} (t (m ⊓ n)).form := by
  have hs := k.sup m n
  obtain ⟨q,hq⟩ := Form.exists_glb (hs.1 (Set.mem_insert _ _))
    (hs.1 (Set.mem_insert_of_mem _ rfl))
  have lo : (t (m ⊓ n)).form ≤ q := by
    apply hq.2
    rintro x (rfl | h)
    · exact k.mono inf_le_left
    · obtain rfl := Set.mem_singleton_iff.mp h; exact k.mono inf_le_right
  have e := Form.deg_lub_add_deg_glb hs hq
  have eq : (t (m ⊓ n)).form = q := by
    by_contra ne
    have lt := Form.deg_strictMono (lo.lt_of_ne ne)
    have add : t (m ⊔ n) + t (m ⊓ n) = t m + t n := by rw [← k.add, ← k.add, add_comm (m ⊔ n), inf_add_sup]
    have a := congrArg Twist.deg add
    rw [Twist.deg_add, Twist.deg_add] at a
    unfold Twist.deg at a
    exact lt.ne (add_left_cancel (a.trans e.symm))
  rwa [eq]

end OAI.NumberTheory.Langlands.OC
