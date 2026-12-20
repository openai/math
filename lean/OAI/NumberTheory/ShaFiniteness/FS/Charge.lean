module

public import OAI.NumberTheory.ShaFiniteness.FS.Tie
public import OAI.NumberTheory.ShaFiniteness.FS.Tilt
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Part

/-!
# Charging a slot

A history of vertical moves changes the slot lattices. At each local
place the protected cut combines the view of the move-cut with all
branches over unaffected vertical places.

We charge both systems of lattices, for canonical and enlarged slot
bundles. The definitions are already made on a basic square with
proposed views on some sublattice of the register. This is useful
during bootstrapping to a folded square.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]
namespace Square

variable (S : Square D)
  (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut)
  (B : S.tape.Hist) (s : S.menu)

def guard (m : Move D.K S.tape.Cut) (u : FinPlace D.K) : (S.slot s).obj.Cut :=
  view s m.X ⊔ ((S.slot s).pr {σ | D.here u σ ≠ m.v}).range

def adjust (u : FinPlace D.K) (L : ((S.slot s).loc u).Lat) :
    ((S.slot s).loc u).Lat :=
  List.foldr (fun m M => if u.1 = m.v.1
    then ((S.slot s).red u (S.guard view s m u)).part M ((S.slot s).shift u m.d M)
    else M) L B

@[simp] theorem adjust_nil (u L) : S.adjust view [] s u L = L := rfl



theorem adjust_cons (m u L) :
    S.adjust view (m :: B) s u L =
      if u.1 = m.v.1 then
        ((S.slot s).red u (S.guard view s m u)).part (S.adjust view B s u L)
          ((S.slot s).shift u m.d (S.adjust view B s u L))
      else S.adjust view B s u L := rfl

theorem adjust_fin :
    ∀ᶠ u in cofinite, ∀ L, S.adjust view B s u L = L := by
  induction B with
  | nil => simp
  | cons m B ih =>
    filter_upwards [D.eventually_fst_ne m.v.1,ih] with u hu he L
    rw [S.adjust_cons,ite_eq_right hu,he]

def basesWith : (S.slot s).Bases :=
  fun u => S.adjust view B s u ((S.slot s).base u)

def enfsWith : (S.slot s).Bases :=
  fun u => S.adjust view B s u ((S.slot s).enf u)

theorem bases_fin : ∀ᶠ u in cofinite, S.basesWith view B s u = (S.slot s).base u :=
  (S.adjust_fin view B s).mono fun _ h => h _

theorem enfs_enf : ∀ᶠ u in cofinite, S.enfsWith view B s u = (S.slot s).enf u :=
  (S.adjust_fin view B s).mono fun _ h => h _

theorem enfs_fin : ∀ᶠ u in cofinite, S.enfsWith view B s u = (S.slot s).base u :=
  ((S.enfs_enf view B s).and (S.slot s).enf_fin).mono fun _ h => h.1.trans h.2

@[implicit_reducible]
def chargedWith (w : ℝ) : S.W.Bundle :=
  ((S.slot s).can w).modify (S.basesWith view B s) (S.bases_fin view B s)



@[implicit_reducible]
def apartWith (w : ℝ) : S.W.Bundle :=
  ((S.slot s).sep w).modify (S.enfsWith view B s) (S.enfs_enf view B s)

theorem chargedWith_nil (w) : S.chargedWith view [] s w = (S.slot s).can w := rfl
theorem apartWith_nil (w) : S.apartWith view [] s w = (S.slot s).sep w := rfl

end Square

namespace FS

variable (S : FS D)

/-- Charged lattices. -/
abbrev bases := S.basesWith S.view

/-- Charged lattices in full separation. -/
abbrev enfs := S.enfsWith S.view

/-- Charged slot at a signed width. -/
abbrev charged := S.chargedWith S.view

/-- Charged slot in full separation. -/
abbrev apart := S.apartWith S.view

theorem bases_fin (B s) : ∀ᶠ u in cofinite, S.bases B s u = (S.slot s).base u :=
  S.toSquare.bases_fin ..

theorem enfs_fin (B s) : ∀ᶠ u in cofinite, S.enfs B s u = (S.slot s).base u :=
  S.toSquare.enfs_fin ..

end FS
end OAI.NumberTheory.ShaFiniteness
