module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Display.Step
import OAI.NumberTheory.Langlands.LatticeModifications.Console.Live
import OAI.NumberTheory.Langlands.AFExact

/-!
# Free cells on a PP display
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

variable {G : Type} [AddCommGroup G] {B : Bench} {W : Heart}
variable {R : Graded B.N G} {e : B.Eye W}

namespace Display

variable (D : Display R e) {v : G}

private theorem pin (h : D.allowed v) :
    ∃ i : IsoA (e.eval (tUnit B.N)) ((D.slot v) (D.jack v)), ∀ p,
      Function.Bijective (fun f : Mor (bead R e (cell B.N v)) p =>
        i.hom ≫ₐ (D.slot v).map (D.j.map f)) := by
  obtain ⟨u,hu⟩ := fire_free R e.active v
  let d := D.decoder h
  let i := u.trans (d.iso _).symm
  refine ⟨i, (spans R e.active).represent (D.j.seq (D.slot v)) i.hom fun x => ?_⟩
  have free := (hu x).comp (entry_bijective _ _)
  have eq (f : Mor (bead R e (cell B.N v)) (bead R e x)) :
      (i.hom ≫ₐ (D.j.seq (D.slot v)).map f) ≫ₐ (d.iso x).hom =
        u.hom ≫ₐ fire v (entry f) := by
    rw [Mor.seq_assoc, d.nat]
    simp [i]

  constructor
  · intro f g e
    exact free.1 ((eq f).symm.trans ((congrArg (· ≫ₐ _) e).trans (eq g)))
  · intro a
    obtain ⟨f,hf⟩ := free.2 (a ≫ₐ (d.iso x).hom)
    exact ⟨f,(d.iso x).hom_monic.cancel.mp ((eq f).trans hf)⟩

theorem sockets [GenerationAPI] (h : Live e)
    (detect : ∀ {X Y} (f : Mor X Y), (∀ z, D.allowed z → (D.slot z).map f = 0) →
      f = 0)
    (hv : D.allowed v) :
    Nonempty (Socket D.j (D.slot v) (bead R e (cell B.N v)) (e.eval (tUnit B.N))) := by
  obtain ⟨i,hi⟩ := pin D hv
  refine Socket.make D.generates.subquot (D.exact _) (h.lifts _) i ?_ hi
  obtain ⟨w⟩ := h.power
  intro X f hf
  refine detect f fun z hz => ?_
  obtain ⟨t⟩ := D.step w (add_sub_cancel v z) hv hz
  apply t.unit.epic.cancel.mp
  rw [Mor.seq_zero, ← t.act.natural]
  change (w.T.right _).map ((D.slot v).map f) ≫ₐ _ = _
  rw [hf, AF.map_zero, Mor.zero_seq]

end Display
end OAI.NumberTheory.Langlands.LatticeModifications.Console
