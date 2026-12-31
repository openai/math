module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Amplifying a lamp's range of arrows

For use with a bare station; here interested in the lamp's eye,
not depth data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open scoped Ac

/-- Extend an eye along a length-preserving exact functor,
respecting the action on passive wires.

Covers specifies the raw arrows allowed in enlarged diagrams, for
any choice of original seed and tester regions.  Need not be literally a storage region
of a larger store. All we need: old arrows give new arrows; and new
arrows commute even here with the old arrows from that tester region
when disjoint. -/
structure Boost {B : Bench} (p : PIT.Lamp B) where
  H : Heart
  push : AF p.C H.C
  active : Active (p.eye.eval.seq push)
  scales : push.Scales 1
  push_wr {X Y : B.N} (f : Mor (p.eye.eval X) (p.eye.eval Y)) (Z : B.N) :
    push.map (p.eye.active.wr f Z) = active.wr (push.map f) Z
  covers (r s : B.S.Region) {X Y : B.N}
    (f : Mor ((p.eye.eval.seq push) X) ((p.eye.eval.seq push) Y)) : Prop
  old {r s : B.S.Region} {X Y : B.N} {f : B.Arr X Y} :
    B.s.Supports r f → covers r s (push.map (p.eye.map f))
  commute {r s : B.S.Region} {X Y Z W : B.N}
    {f : Mor ((p.eye.eval.seq push) X) ((p.eye.eval.seq push) Y)} {g : B.Arr Z W} :
    covers r s f → B.s.Supports s g → Disjoint r s → active.Commute f (push.map (p.eye.map g))

namespace Boost
variable {B : Bench} {p : PIT.Lamp B}

@[implicit_reducible]
def id (p : PIT.Lamp B) : Boost p where
  H := p.H
  push := .id p.C
  active := p.eye.active
  scales := AF.scales_id _
  push_wr _ _ := rfl
  covers r _ _ _ f := p.eye.store.Supports r f
  old h := p.eye.supports_map h
  commute h k := h.commute (p.eye.supports_map k)

variable (b : Boost p) {X Y Z : B.N}

abbrev eval := p.eye.eval.seq b.push

/-- An old arrow of the integral system as seen after boost. -/
def map (f : B.Arr X Y) : Mor (b.eval X) (b.eval Y) := b.push.map (p.eye.map f)

@[simp] theorem map_passive (f : Mor X Y) : b.map (B.F.map f) = b.eval.map f := rfl

@[simp] theorem map_seq (f : B.Arr X Y) (g : B.Arr Y Z) :
    b.map (f ≫ₐ g) = b.map f ≫ₐ b.map g := by simp [map]

@[simp] theorem map_zero (X Y : B.N) : b.map (0 : B.Arr X Y) = 0 := by simp [map]

@[simp] theorem map_wr (f : B.Arr X Y) (Z : B.N) :
    b.map (B.A.wr f Z) = b.active.wr (b.map f) Z := by simp [map, b.push_wr]

@[simp] theorem map_wl (X : B.N) (f : B.Arr Y Z) :
    b.map (B.A.wl X f) = b.active.wl X (b.map f) := by
  simp only [Active.wl, map_seq, map_passive, map_wr]

end Boost
end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
