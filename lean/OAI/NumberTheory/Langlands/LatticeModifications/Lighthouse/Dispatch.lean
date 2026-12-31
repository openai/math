module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Radiance
public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Wizard
public import OAI.NumberTheory.Langlands.LatticeModifications.Bid
public import OAI.NumberTheory.Langlands.LatticeModifications.Weak

/-! Dispatch: two wings of a launch. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse

open scoped Ac
open PIT LongBridge Ministry Clerk Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω} {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}

open Peak Rees _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall

variable {R : Roster} {B : Wall.Shape R} {x y : Pod B M}

def frame (T : Clerk.Scope Ω) : Frame Ω T.R where
  n t := t.1
  mask _ m := T.cell m
  area _ m := Worth.mass Ω (T.cell m)
  pos _ m := T.cell_pos m

section
variable {v : Arena B M} (Q : Ministry.Floor v.wheel h e)
  (f : Feather s v.F) (θ : e.O.Prices v.m.Q) (i : Sail e x) (k : Sail e y)

structure Flies (a : v.Ramp x) : Prop where
  reins : ∃ c, Q.Reins (v := v) i.π i.d c
  ventures : e.Ventures v.m θ i.π a.map i.d

structure Launched (q : Duo x y v) : Prop where
  barometric : e.Barometric v.m f θ
  lanes : v.m.HasLanes
  loose : q.Loose
  left : Flies Q θ i q.left
  right : Flies Q θ k q.right
end

variable [Serre.Available.{0}]

class DispatchKit : Prop where
  radiance
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
    {e : Eagle s Ω} {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
    {R : Roster} {B : Wall.Shape R} {x y : Pod B M}
    (v : Council B M) (T : Clerk.Scope Ω) {Q : Ministry.Floor v.st h e}
    {f : Feather s v.st.F} {θ : e.O.Prices v.m.Q} {i : Sail e x} {k : Sail e y}
    {q : Duo x y (v.arena T.R)} :
    Wealth M → v.st.U.CI → Q.Basic → Aura Q f.paint → Parity Q f.paint →
    Launched Q f θ i k q →
    Radiance Q f.paint i k q
      (Q.envelope (v := v.arena T.R) (frame T) θ)

end OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse
