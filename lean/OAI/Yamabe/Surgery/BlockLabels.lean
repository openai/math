module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic

namespace OAI

/-!
# Pants block labels

Block `false`: `P012 × P345`.
Block `true`: `P9ℓk × P867` (factors swapped vs manuscript).

Seams are polarized, first-factor cuff to second-factor cuff.
Thus every corner circuit word in the manuscript goes forwards.
This reverses manuscript face-pair crossings `49 5k 8ℓ`.

Source first-factor cuff `e`, second-factor cuff `j`.
Target first-factor cuff `e.perm j`, second-factor cuff `e.dst`.
Let σ=`e.sign`, D=`e.twist j`, δ=`e.shift j`.
In coordinates (momentum p, angle a) in first factor and
(momentum q, angle b) in second, period 1, the seam identification is

  p' = q − Dp, a' = σ b,
  q' = −p,     b' = −σ(a + D b) + δ.

The +1/2 translation is at k→5, across cuff 7. In the developed
coordinates p,q at sector (2,5), the positive (CCW) half-turn first
crosses 2→7, then k→5, and `τ` closes it by a *negative* half-turn
in the cuff-5 angle.
-/

@[expose] public section
namespace Yamabe.Surgery

/-- A block and a cuff index; as seam, always based at the first factor. -/
@[ext]
structure Seam where
  block : Bool
  cuff : Fin 3
deriving DecidableEq, Inhabited

/-- One of the 18 corners in the two blocks before gluings. -/
@[ext]
structure Sector where
  edge : Seam
  cuff : Fin 3
deriving DecidableEq, Inhabited

namespace Seam

instance : Fintype Seam :=
  Fintype.ofEquiv (Bool × Fin 3)
    ⟨fun t => ⟨t.1,t.2⟩, fun x => (x.block,x.cuff), fun _ => rfl, fun _ => rfl⟩

instance (P : Seam → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (∀ i j, P ⟨i,j⟩) ⟨fun h x => h x.block x.cuff, fun h _ _ => h _⟩

instance (P : Seam → Prop) [DecidablePred P] : Decidable (∃ x, P x) :=
  decidable_of_iff (∃ i j, P ⟨i,j⟩)
    ⟨fun ⟨_,_,h⟩ => ⟨_,h⟩, fun ⟨x,h⟩ => ⟨x.block,x.cuff,h⟩⟩

end Seam

namespace Sector

instance : Fintype Sector :=
  Fintype.ofEquiv (Seam × Fin 3)
    ⟨fun t => ⟨t.1,t.2⟩, fun x => (x.edge,x.cuff), fun _ => rfl, fun _ => rfl⟩

instance (P : Sector → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (∀ i j, P ⟨i,j⟩) ⟨fun h x => h x.edge x.cuff, fun h _ _ => h _⟩

instance (P : Sector → Prop) [DecidablePred P] : Decidable (∃ x, P x) :=
  decidable_of_iff (∃ i j, P ⟨i,j⟩)
    ⟨fun ⟨_,_,h⟩ => ⟨_,h⟩, fun ⟨x,h⟩ => ⟨x.edge,x.cuff,h⟩⟩

end Sector

namespace Seam

def triple {α : Sort*} (x y z : α) (i : Fin 3) : α :=
  match i.val with
  | 0 => x
  | 1 => y
  | _ => z

/-- Table in source cuff labels order: 0,1,2; 9,ℓ,k. -/
def six {α : Sort*} (a b c d e f : α) (x : Seam) : α :=
  match x.block with
  | false => triple a b c x.cuff
  | true => triple d e f x.cuff

/-- From the first-factor cuff to the matched second-factor cuff. -/
def dst : Seam → Seam :=
  six ⟨false,0⟩ ⟨true,1⟩ ⟨true,2⟩   ⟨false,1⟩ ⟨true,0⟩ ⟨false,2⟩

def source : Seam → Seam :=
  six ⟨false,0⟩ ⟨true,0⟩ ⟨true,2⟩   ⟨true,1⟩ ⟨false,1⟩ ⟨false,2⟩

def sign : Seam → ℤ := six (-1) 1 1 1 (-1) (-1)

def twist : Seam → Fin 3 → ℤ :=
  six (triple 0 0 0) (triple 0 (-1) 1) (triple 0 0 0)
      (triple 1 0 (-1)) (triple 0 1 (-1)) (triple 1 (-1) 0)

def shifted : Seam → Fin 3 → Bool :=
  fun e j => e.block && decide (e.cuff = 2) && decide (j = 2)

noncomputable def shift (e : Seam) (j : Fin 3) : ℝ :=
  if shifted e j then 1/2 else 0

/-- Matching of the transverse pants cuffs. -/
def perm : Seam → (Fin 3 ≃ Fin 3) :=
  let tr10 := (⟨triple 1 0 2, triple 1 0 2, by intro; decide +revert, by intro; decide +revert⟩ :
    Fin 3 ≃ Fin 3)
  let tr21 := (⟨triple 0 2 1, triple 0 2 1, by intro; decide +revert, by intro; decide +revert⟩ :
    Fin 3 ≃ Fin 3)
  six tr10 tr21 (Equiv.refl _)
    ⟨triple 2 0 1, triple 1 2 0, by intro; decide +revert, by intro; decide +revert⟩ tr21 tr10

@[simp] theorem source_dst : ∀ e : Seam, e.dst.source = e := by decide
@[simp] theorem dst_source : ∀ e : Seam, e.source.dst = e := by decide
theorem sign_cases : ∀ e : Seam, e.sign = 1 ∨ e.sign = -1 := by decide
theorem twist_sum : ∀ e : Seam, e.twist 0 + e.twist 1 + e.twist 2 = 0 := by decide

end Seam

namespace Sector

def second (s : Sector) : Seam := ⟨s.edge.block,s.cuff⟩

def next (s : Sector) : Sector :=
  ⟨⟨s.edge.dst.block, s.edge.perm s.cuff⟩, s.edge.dst.cuff⟩

def prev (s : Sector) : Sector :=
  let e := Seam.source ⟨s.edge.block,s.cuff⟩
  ⟨e,e.perm.symm s.edge.cuff⟩

@[simp] theorem prev_next : ∀ s : Sector, s.next.prev = s := by decide
@[simp] theorem next_prev : ∀ s : Sector, s.prev.next = s := by decide

@[simp] theorem second_next (s : Sector) : s.next.second = s.edge.dst := rfl
@[simp] theorem edge_prev (s : Sector) : s.prev.edge = s.second.source := rfl

end Sector
end Yamabe.Surgery

end

end OAI
