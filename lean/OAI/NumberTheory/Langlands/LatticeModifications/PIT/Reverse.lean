module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Challenge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterRise

/-!
# Challenge reversal and switching

Reversal: after a fresh term offset x, find a pulse into the shifted-source,
and a column lifting it under shifted aims. Ask too that x pairs with a
fresh term u by another pulse (enables undoing the shift).

Switches for rank: compare a packet with a fresh term of matching label
by common x, using pulses termwise.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I D ι : Type} {M : Machine I}

def together (X Y : I → Tokens) := fun i => X i ∪ Y i

/-- Restore a pulse on the union as a column to the atom pair.
Needs disjointness when used. -/
def toPair {X Y : I → Tokens} (g : Pulse M (together X Y)) :
    Shot M ((Batch.text M X).mul (Batch.text M Y)) := fun i j => fun _ _ => by
  classical
  exact if h : deg (together X Y i) = deg (X i) + deg (Y i) - 0 then
    (Car.mk (g i j ≫ₐ (M.bench i).F.map (
      (tLUnit _).inv ≫ₐ ((tLUnit _).inv ▷ₐ _)))).regrade h else 0

variable [AddCommGroup D]

/-- Eligible switch: licensed as pulse, shot supported. -/
structure Edict.Switch (e : Edict M D ι) (fee : Entry I D)
    {Y} (g : Pulse M Y) : Prop where
  pulses : e.toOrders.Pulses e.st.U fee g
  legal : e.loom.Legal (Pulse.shot g)

/-- Termwise pulses to a batch with x. -/
def Edict.SwitchArray (e : Edict M D ι) (fee : Entry I D)
    (X : I → Tokens) (p : Batch M.N) :=
  ∃ a : ∀ i (j : (p i).idx), M.Mask i →
      EntryCoin M i (X i ∪ word ((p i).term j)),
    ∀ Y (g : Pulse M Y),
      (∀ᶠ i in e.st.U.f, ∃ j : (p i).idx,
        ∃ h : X i ∪ word ((p i).term j) = Y i, (show _ → EntryCoin M i (Y i) from h ▸ a i j) = g i) →
          e.Switch fee g

namespace Edict
variable (e : Edict M D ι)

abbrev TermOK (s : Term I D) := s.OK e.st e.roles

/-- Rank criterion. -/
def Switching :=
  ∀ (s : Term I D) (p : Sheet M.N D),
    e.TermOK s → e.loom.OK p →
    apartFrom e.st s.text p.box.use →
    e.head.lab s.tag = e.head.lab p.tag →
      ∃ x : Term I D, e.TermOK x ∧
        apartFrom e.st x.text s.text ∧ apartFrom e.st x.text p.box.use ∧
        (∃ g : Pulse M (together x.text s.text), e.Switch (x.tag+s.tag) g) ∧
        e.SwitchArray (x.tag+p.tag) x.text p.box

end Edict

def Edict.Recoil (e : Edict M D ι) (x : Term I D) (A : I → Tokens) (r : Region M) :=
  ∃ u : Term I D,
    e.TermOK u ∧ apartFrom e.st u.text x.text ∧ apartFrom e.st u.text A ∧
    ∃ w : Pulse M (together u.text x.text),
      e.Switch (u.tag+x.tag) w ∧ (Pulse.shot w).Uses e.st.U (fun i => (r i)ᶜ)

namespace Challenge

variable {s : Term I D} (c : Challenge M s)

/-- Reversal: pulse and lifting column. May avoid an arbitrary reserved
inventory; the recoil pulse is asked to avoid any reserved thin region. -/
def Reversal (e : Edict M D ι) :=
  ∀ A, Usage e.st.U e.st.K e.st.F e.roles A →
  ∀ r, ThinZone e.st.U r →
    ∃ x : Term I D, e.TermOK x ∧ apartFrom e.st x.text A ∧ e.Recoil x A r ∧
      ∃ v : Pulse M (together x.text s.text), e.Switch (x.tag+s.tag) v ∧
      ∃ y : ∀ j, Shot M (x.sheet M * c.port j).box,
        (∀ j, e.program.Go false 1 (x.sheet M * c.port j) (y j)) ∧
        ∀ k, e.program.Go true 1 (x.sheet M * c.dest k)
          ((toPair v).seq ((c.aim k).wl (x.sheet M).box) -
            ∑ j, (y j).seq ((c.via j k).wl (x.sheet M).box))

end Challenge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
