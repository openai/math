module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

/-!
# Dialing a period on variant stations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace PIT

open Supply

structure Dials (I : Type) where
  batch : ℕ
  pad : ℚ
  starts : I → Tokens → Prop
  trim : (I → Tokens) → Prop

/-- Adjust station parameters without changing kit, face, or scales.
No promise of lamp tests after dialing. -/
@[instance_reducible]
def Station.dial {I : Type} (s : Station I) (k : Dials I) : Station I :=
  { s with
    batch := k.batch
    pad := k.pad
    starts := k.starts
    trim := k.trim }

end PIT

namespace Custodian

open PIT Supply

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {s : Station I}
 {D : Deck s.U} {b : Books h.gears} {c : I → Vacuum.RateCard} {W : ℝ}

lemma Printing.dial (v : Printing s D c b) (k : Dials I) :
    Printing (s.dial k) D c b :=
  ⟨v.valid, v.kit, v.sorted, v.scale, v.written⟩

lemma Booklet.Imprint.dial {S : Type*} {l : Booklet h b S}
    (v : l.Imprint s D c W) (k : Dials I) :
    l.Imprint (s.dial k) D c W :=
  ⟨v.pos, v.alignment, v.deep⟩

namespace Period

variable {σ : Type} {O : Pillar.Orchard σ} (q : Period s h O)

@[instance_reducible]
def dial (k : Dials I) : Period (s.dial k) h O :=
  ⟨q.lit,q.D,q.c,q.b,q.booklet,q.W,q.paint⟩

lemma Good.dial {q : Period s h O} (v : q.Good) (k : Dials I) :
    (q.dial k).Good :=
  ⟨v.sound,v.debit,v.free,v.sleeve,v.printing.dial k,v.imprint.dial k,v.extensive,v.trusted⟩

end Period
end Custodian

end OAI.NumberTheory.Langlands.LatticeModifications
