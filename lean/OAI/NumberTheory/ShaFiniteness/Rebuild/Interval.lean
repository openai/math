module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Bin
public import OAI.NumberTheory.ShaFiniteness.FS.Fine

/-!
# The bin interval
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

theorem mass_nonneg : 0 ≤ b.mass := sub_nonneg.mpr (len_mono b.le)

@[simp] theorem wt_lo : b.wt b.lo = 0 := sub_self _

theorem wt_hi : b.wt b.hi = b.mass := rfl

theorem fine_low : b.Fine b.lo := ⟨le_rfl,b.le,b.fine_lo⟩

theorem fine_high : b.Fine b.hi := ⟨b.le,le_rfl,b.fine_hi⟩

@[simp] theorem valid_nil : b.Valid [] := ⟨History.at_nil _,History.on_nil _⟩

variable {b} {X Y : S.tape.Cut} {B : S.tape.Hist} {m : Move D.K S.tape.Cut}

theorem Fine.good (h : b.Fine X) : b.Good X := ⟨h.lo,h.hi,h.cut.good⟩

variable (b) in
theorem good_lo : b.Good b.lo := b.fine_low.good

variable (b) in
theorem good_hi : b.Good b.hi := b.fine_high.good

theorem Good.wt_nonneg (h : b.Good X) : 0 ≤ b.wt X :=
  sub_nonneg.mpr (len_mono h.lo)

theorem Good.wt_le (h : b.Good X) : b.wt X ≤ b.mass :=
  sub_le_sub (len_mono h.hi) le_rfl


theorem Good.inf (h : b.Good X) (k : b.Good Y) : b.Good (X ⊓ Y) :=
  ⟨le_inf h.lo k.lo,inf_le_left.trans h.hi,h.cut.inf k.cut⟩

theorem Good.sup (h : b.Good X) (k : b.Good Y) : b.Good (X ⊔ Y) :=
  ⟨h.lo.trans le_sup_left,sup_le h.hi k.hi,h.cut.sup k.cut⟩


theorem Fine.inf (h : b.Fine X) (k : b.Fine Y) : b.Fine (X ⊓ Y) :=
  ⟨le_inf h.lo k.lo,inf_le_left.trans h.hi,h.cut.inf k.cut⟩

theorem Fine.sup (h : b.Fine X) (k : b.Fine Y) : b.Fine (X ⊔ Y) :=
  ⟨h.lo.trans le_sup_left,sup_le h.hi k.hi,h.cut.sup k.cut⟩


namespace Valid

theorem cons (k : b.Valid B) (hm : b.Fine m.X) (ha : Unram D.K m.v.1) :
    b.Valid (m :: B) :=
  ⟨k.active.cons ha,k.fine.cons hm⟩

theorem head (k : b.Valid (m :: B)) : b.Fine m.X := k.fine.head

theorem tail (k : b.Valid (m :: B)) : b.Valid B := ⟨k.active.tail,k.fine.tail⟩

theorem append (k : b.Valid B) : S.Valid (B ++ b.H) :=
  ⟨(History.at_append ..).mpr ⟨k.active,b.valid.active⟩,
   (History.on_append ..).mpr ⟨k.fine.imp fun _ => Fine.cut,b.valid.fine⟩⟩

end Valid
end FS.Bin
end OAI.NumberTheory.ShaFiniteness
