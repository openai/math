module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Dispatch
public import OAI.NumberTheory.ShaFiniteness.Tape.Overlap

/-!
# Two radix blocks in a bin

The preimage in the wide numerator of the sum of two blocks contains
the original block sum. The overlap of the original blocks has length
of the sections at the starting width `a`. The low endpoint's affine
length profile cancels this overlap and the denominator length in the
wide space exactly. Thus the two interval blocks fill the dimension
they should (with disjoint images).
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

variable (q : Nat.Primes) {d v w : ℝ}


theorem len_denom (hw : 0 ≤ w) :
    len (b.denom w) = S.tape.deg b.H b.lo + (b.a + w) * len b.lo :=
  b.opt_lo.len_sec (by linarith)

theorem len_numer (w) : len (b.numer w) = (b.stockObj w).vol + len (b.denom w) := by
  rw [stockObj,Cut.vol_interval,gap,inf_eq_right.mpr (b.denom_le w),sub_add_cancel]

private theorem pre_mass (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : w = d + v) :
    len ((S.send 1 (b.a+d) (b.a+w)).map (b.numer d) ⊔
      (S.send (D.pow q d) (b.a+v) (b.a+w)).map (b.numer v)) =
        (b.stockObj d).vol + (b.stockObj v).vol + len (b.denom w) := by
  have k : b.a + v + d ≤ b.a + w := by linarith
  have h := ValLat.len_val ((S.send 1 (b.a+d) (b.a+w)).map (b.numer d))
    ((S.send (D.pow q d) (b.a+v) (b.a+w)).map (b.numer v))
  rw [S.tape.len_overlap_sections q (S.tape.module_sec b.H b.hi)
      (S.tape.prefixClosed_sec ..) hd (s := b.a) rfl (by linarith) k,
    Hom.len_map_of_injective (S.send_one_inj (by linarith)),
    Hom.len_map_of_injective (S.send_pow_inj q hd k),
    b.opt_hi.sec_eq (by linarith [b.δ_nonneg]),← b.opt_lo.sec_eq le_rfl,
    b.opt_lo.len_sec le_rfl,b.len_numer,b.len_numer,b.len_denom hd,b.len_denom hv] at h
  rw [b.len_denom (by linarith)]
  linear_combination h - len b.lo * hw


omit [TapeTheory] in
private theorem disjoint_of_mass {C : Stage} [C.Full] {X Y Z : C.Obj} (f : X ⟶ₒ Z) (g : Y ⟶ₒ Z)
    (h : X.vol + Y.vol ≤ len (f.range ⊔ g.range)) :
    f.range ⊓ g.range = ⊥ := by
  have k : len f.range + len g.range ≤ X.vol + Y.vol :=
    add_le_add (f.len_map_le ⊤) (g.len_map_le ⊤)
  refine len_eq_zero.mp (le_antisymm ?_ (len_nonneg _))
  linear_combination k + h + ValLat.len_val f.range g.range

theorem radix (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : w = d + v) :
    (b.send 1 d w).range ⊓ (b.send (D.pow q d) v w).range = ⊥ := by
  apply disjoint_of_mass
  rw [← add_le_add_iff_right (len (b.numer w ⊓ b.denom w)), ← Cut.len_pre,
    inf_eq_right.mpr (b.denom_le w), ← b.pre_mass q hd hv hw,Cut.pre_sup,
    (b.desc_one (by linarith)).send_eq,(b.desc_pow q hd (by linarith)).send_eq,
    Hom.pre_range,Hom.pre_range]
  exact len_mono (sup_le_sup le_sup_right le_sup_right)

end FS.Bin
end OAI.NumberTheory.ShaFiniteness
