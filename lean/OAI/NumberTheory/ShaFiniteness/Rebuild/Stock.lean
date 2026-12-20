module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Counts

/-!
# Bin section spaces

Vulnerable to delays at either endpoint; to get the right mass we have to
take a quotient by the low endpoint, and the width shift by its delay is
crucial. Despite changing delays of the high endpoint as we extend a
history, all relative sections are well-defined in this one family of spaces:
the denominator stays fixed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology Stage.Obj WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace FS.Bin

variable {S : FS D} (b : S.Bin)

abbrev denom (w : ℝ) := S.tape.sec b.H b.lo (b.a + w)
abbrev numer (w : ℝ) := S.tape.sec b.H b.hi (b.a + w)

theorem denom_le (w) : b.denom w ≤ b.numer w :=
  S.tape.sec_mono _ b.le _

theorem neutral_denom (w) : (S.V (b.a+w)).Neutral (b.denom w) :=
  S.tape.neutral_sec _ _ _

theorem neutral_numer (w) : (S.V (b.a+w)).Neutral (b.numer w) :=
  S.tape.neutral_sec _ _ _

abbrev stockObj (w : ℝ) := (b.denom w).interval (b.numer w)

abbrev stock (w : ℝ) :=
  (S.V (b.a + w)).interval (b.denom w) (b.numer w) (b.denom_le w)
    (b.neutral_denom w).good (b.neutral_numer w).good

theorem semistable_stock (w) : (b.stock w).Semistable :=
  (S.neutral (b.a + w)).interval (b.denom_le w) (b.neutral_denom w) (b.neutral_numer w)

theorem vol_stock (w) : (b.stockObj w).vol = b.value [] w := by
  rw [stockObj,Cut.vol_interval,gap,inf_eq_right.mpr (b.denom_le w)]
  rfl


/-- Relative sections in the bin. -/
def sect (B : S.tape.Hist) (X : S.tape.Cut) (w : ℝ) : (b.stockObj w).Cut :=
  (b.denom w).part (b.numer w) (S.tape.sec (B ++ b.H) X (b.a+w))

theorem sect_mono (B) {X Y} (h : X ≤ Y) (w) : b.sect B X w ≤ b.sect B Y w :=
  Cut.part_mono _ _ (S.tape.sec_mono _ h _)

variable {b} {X Y : S.tape.Cut} {B : S.tape.Hist} {m : Move D.K S.tape.Cut}

theorem sec_le_numer (h : X ≤ b.hi) (B : S.tape.Hist) (w) :
    S.tape.sec (B ++ b.H) X (b.a+w) ≤ b.numer w := by
  induction B with
  | nil => exact S.tape.sec_mono _ h _
  | cons m B ih =>
    rw [List.cons_append]
    exact le_trans (inf_le_inf (S.tape.sol_anti m _ _) le_rfl) ih

namespace Valid

variable (k : b.Valid B)
include k

theorem denom_le_sec (hx : b.lo ≤ X) (w) :
    b.denom w ≤ S.tape.sec (B ++ b.H) X (b.a+w) := by
  rw [denom,← k.sec_lo]
  exact S.tape.sec_mono _ hx _

theorem pre_sect (hx : b.Fine X) (w) :
    (b.denom w).pre (b.numer w) (b.sect B X w) = S.tape.sec (B ++ b.H) X (b.a+w) :=
  Cut.pre_part_of_le _ _ (k.denom_le_sec hx.lo _) (sec_le_numer hx.hi _ _)

theorem len_sect (hx : b.Fine X) (w) : len (b.sect B X w) = b.count B X w := by
  rw [count,k.sec_lo,← k.pre_sect hx,Cut.len_pre,inf_eq_right.mpr (b.denom_le w),
    add_sub_cancel_right]


theorem neutral_sect (hx : b.Fine X) (w) : (b.stock w).Neutral (b.sect B X w) := by
  rw [Bundle.Neutral,Bundle.deg_interval,k.pre_sect hx,(b.neutral_denom w).price,
    neg_zero,WithBot.coe_zero,add_zero]
  exact S.tape.neutral_sec _ _ _

theorem sect_le (hx : b.Fine X) {C} (k' : b.Valid C) (hy : b.Fine Y) (w) :
    b.sect B X w ≤ b.sect C Y w ↔
      S.tape.sec (B ++ b.H) X (b.a+w) ≤ S.tape.sec (C ++ b.H) Y (b.a+w) := by
  rw [← Cut.pre_le_pre,k.pre_sect hx,k'.pre_sect hy]

end Valid

theorem Valid.anchor (k : b.Valid (m :: B)) (w) :
    b.sect B m.X w ≤ b.sect (m :: B) b.hi w := by
  rw [k.tail.sect_le k.head k b.fine_high,List.cons_append]
  exact le_inf (S.tape.sol_cons k.head.cut.small _ _)
    ((S.tape.sec_le_sat ..).trans (S.tape.sat_mono k.head.hi _))

variable (b) in
theorem sect_top (w) : b.sect [] b.hi w = ⊤ := by
  apply Cut.pre_injective
  rw [Cut.pre_top,b.valid_nil.pre_sect b.fine_high]
  rfl

end FS.Bin
end OAI.NumberTheory.ShaFiniteness
