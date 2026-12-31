module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TesterCore

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.WindCone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Breeze
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.PackTest

/-! # Relief board through a packet -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

open _root_.CategoryTheory Program

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι}

open Cube
variable {n : ℕ} {d : Fin n → D} (h : e.Basic) (a : ∀ i, e.head.eff (d i))

namespace Basic

variable (p : e.Packet)
include h a

theorem wind_wl : e.program.Runs ((reliefBoard M d).wl p.val) :=
  (h.wind_runs a).wl p.ok fun _ => e.compatible_symm (e.pure_compatible _ _)

def tide : Vtx n ⥤ e.Packet :=
  (h.wind_wl a p).cube

theorem tide_null (b : e.apart d) :
    e.program.test.null (Cube.tot (h.tide a p)) :=
  e.program.test.null_of_rel
    (((h.wind_tile a b).wl (h.wind_runs a) p.ok).rel (h.wind_wl a p))

theorem tide_tracks {s t} (f : s ⟶ t) :
    Track ((h.tide a p).map f) :=
  ⟨_,⟨(h.wind_wl a p).go (le f),rfl⟩,rfl,heq_of_eq (MX.wl_id _ _)⟩

def slack (s) :
    (h.tide a (e.lean p (-wane d s))).obj s ≅ p :=
  Loom.Pass.iso <| Loom.pass (d := Rib.right _) h.good (by
    change p.val.tag + .pure (-wane d s) + .pure (wane d s) = _
    rw [add_assoc]
    exact (congrArg (p.val.tag + ·)
      (show _ = 0 from Entry.ext (add_zero _) (add_zero _) (neg_add_cancel _))).trans (add_zero _))
    (Rib.guarded_right h.good _)

theorem tide_step_eq {s t} {j} (b : Step s t j) :
    (h.leans.wind (-(d j))).obj ((h.tide a p).obj s) = (h.tide a p).obj t := by
  refine packet_ext rfl ?_
  change p.val.tag + .pure (wane d s) + .pure (-(d j)) = p.val.tag + .pure (wane d t)
  rw [add_assoc,← wind_step (d := d) b,pure_minus]

theorem tide_step {s t} {j} (b : Step s t j) (f : s ⟶ t) :
    (h.tide a p).map f =
      (h.leans.fly (a j)).app ((h.tide a p).obj s) ≫ eqToHom (h.tide_step_eq a p b) :=
  (h.tide_tracks a p f).uniq ((Track.fly h.leans _ _).comp (.cast _))

end Basic

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
