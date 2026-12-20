module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Credit
public import OAI.NumberTheory.ShaFiniteness.Fee.Monotone

/-!
# Nonnegativity of credits
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace FS.Bin

variable {S : FS D} (b : S.Bin)

theorem credit_nonneg (f) : 0 ≤ b.credit f :=
  sub_nonneg.mpr (b.valid.phi_mono b.sp b.fine_lo b.sp_lo b.opt_lo
    b.fine_hi b.sp_hi b.opt_hi b.le (le_add_of_nonneg_right b.δ_nonneg) f)

end FS.Bin
end OAI.NumberTheory.ShaFiniteness
