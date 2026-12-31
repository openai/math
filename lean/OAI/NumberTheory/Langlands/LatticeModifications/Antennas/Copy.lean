module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Rewind

/-! # Reprinting rulers with literal same packets and tags -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open PIT

variable {I D T : Type} [SmallCategory T]
variable {M : Machine I} {R : M.Revision}

/-- A ruler over a changed mask/book with prescribed same packets
and tags. -/
structure Copy (R : M.Revision) (r : Ruler M D T) where
  map {a b} : (a ⟶ b) → MX (M.revise R) (r.reel.packet a) (r.reel.packet b)

namespace Copy

variable {r : Ruler M D T}

abbrev ruler (c : Copy R r) : Ruler (M.revise R) D T where
  reel := ⟨r.reel.packet,c.map⟩
  tag := r.tag

theorem exists_of_twin {t : Ruler (M.revise R) D T} {U : UFrame I}
    (h : Ruler.Twin U r t) :
    ∃ c : Copy R r, c.ruler = t := by
  rcases r with ⟨⟨p,k⟩,a⟩
  rcases t with ⟨⟨q,l⟩,b⟩
  have e : p = q := funext h.packet
  have f : a = b := funext h.tag
  subst q b
  exact ⟨⟨l⟩,rfl⟩

end Copy

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
