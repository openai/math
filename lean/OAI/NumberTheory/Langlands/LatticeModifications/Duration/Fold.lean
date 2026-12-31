module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Cash
import OAI.NumberTheory.Langlands.BL.BLInterval

/-!
# Window cash is exactly the lattice interval
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open CategoryTheory.Langlands

open FB BL

universe u

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}]
  {A : Row (FB C)} {d : ℝ}

/-- Return the window predicate corresponding to a lattice, if it belongs. -/
def purse (d : ℝ) (x : system C A) : Sb (win d A.obj) :=
  Classical.epsilon (fun U => cash A U = x)

lemma gap_cash_lim (A : Row (FB C)) (hd : 0 ≤ d) (U V : Sb (win d A.obj)) :
    gap (cash A U) (cash A V) = A.dim⁻¹ * gap U V := by
  rw [cash, cash, gap_shift_shift, Row.gap_point, gap_ofSb hd]

lemma cash_le_cash {U V : Sb (win d A.obj)} : cash A U ≤ cash A V ↔ U ≤ V := by
  rw [cash, cash, shift_le_shift_iff, Row.point_le_point, ofSb_le_ofSb]

lemma purse_cash (A : Row (FB C)) (_hd : 0 ≤ d) (U : Sb (win d A.obj)) :
    purse d (cash A U) = U := by
  have h : cash A (purse d (cash A U)) = cash A U :=
    Classical.epsilon_spec (p := fun V => cash A V = cash A U) ⟨U, rfl⟩
  exact le_antisymm (cash_le_cash.mp h.le) (cash_le_cash.mp h.ge)

lemma cash_purse [LengthComplete C] {x : system C A} (hx : 0 ≤ x)
    (hd : x ≤ shift 0 d) (nd : 0 ≤ d) : cash A (purse d x) = x := by
  refine Classical.epsilon_spec (p := fun U : Sb (win d A.obj) => cash A U = x) ?_
  have lo : shift 0 (-d) ≤ shift x (-d) := shift_le_shift_iff.mpr hx
  have hi := le_shift_iff.mp hd
  obtain ⟨y, hy⟩ := A.exists_point (x := shift x (-d)) ⟨d, lo, hi.trans (le_shift _ nd)⟩
  have hy₁ : shift (base A.obj) (-d) ≤ y := A.point_le_point.mp (by
    rw [Row.point_shift, Row.point_base, hy]
    exact lo)
  have hy₂ : y ≤ base A.obj := A.point_le_point.mp (by
    rw [Row.point_base, hy]
    exact hi)
  obtain ⟨U, hu⟩ := (ofSbIso nd).surjective ⟨y, hy₁, hy₂⟩
  have eq : ofSb U = y := congrArg Subtype.val hu
  exact ⟨U, by rw [cash, eq, hy, shift_shift, neg_add_cancel, shift_zero]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
