module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Flex
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Relief
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.PackTest
import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.Cube.Triangle

/-! # Basic edicts bend -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

open _root_.CategoryTheory

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} (e : Edict M D ι)

open Program

namespace Basic

variable {e} (h : e.Basic)

def leanIso (d : D) :
    acted (𝟭 e.Packet) (e.pure_compatible d) ≅ h.leans.wind d :=
  NatIso.ofComponents (fun p => Loom.Pass.iso (h.leanLeft p d)) (by
    intro p q f
    have a := e.program.go_rep f
    refine Program.arrow_square
      (p := pair (e.pure_compatible d p))
      (q := pair (e.pure_compatible d q))
      (s := e.lean p d)
      (t := e.lean q d)
      (.wl p.ok q.ok (e.pure d).ok a)
      (h.lean_go d a) (h.leanLeft p d).1 (h.leanLeft q d).1
      (same_eq (Rib.left_nat _).symm))

open Cube

include h

theorem bends : e.Bends where
  toLeans := h.leans
  preserves d := by
    rintro _ ⟨n,B,c,tile,rfl⟩
    have k := (action (e.pure_compatible d)).preserves _ (tile.rel c)
    rw [map_tot] at k ⊢
    exact e.program.test.thick_null.toStable.via_iso
      ((totFunctor n e.Packet).mapIso
        (CategoryTheory.Functor.isoWhiskerLeft c.cube (h.leanIso d)))
      (e.program.test.null_of_rel k)

end Basic

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
