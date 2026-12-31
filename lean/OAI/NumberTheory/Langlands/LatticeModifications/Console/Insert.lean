module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Display.Step
public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inversion.TrimFamily
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Positive
import OAI.NumberTheory.Langlands.HallShift

/-!
# Trial rows as natural transformations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

variable {G : Type} [AddCommGroup G] {B : Bench} {W : Heart}
variable {R : Graded B.N G} {e : B.Eye W}

open Shuttle.Inversion
open Supply

variable {D : Display R e} {w : e.Power} {z : G}

namespace Display.Step

variable {v d : G} (t : D.Step w v d z)
variable {P L : B.N} (q : Mor P (R.v d ⊗ₒ L))

theorem insert_square {Y : B.N} (p : Mor P (Y ⊗ₒ L))
    {X X' Z Z' : W.C}
    (f : Mor (w.T X Y) Z) (f' : Mor (w.T X' Y) Z')
    (u : Mor X X') (a : Mor Z Z')
    (h : f ≫ₐ a = (w.T.right Y).map u ≫ₐ f') :
    w.T.insert p f ≫ₐ (w.T.right L).map a =
      (w.T.right P).map u ≫ₐ w.T.insert p f' := by
  change _ ≫ₐ w.T.map _ _ = _
  rw [← insert_comp_right, h]
  simpa only [Mor.seq_aid, w.T.map_aid] using! insert_comp w.T p f' u (aid _)

def insert : AT ((D.slot v).seq (w.T.right P)) ((D.slot z).seq (w.T.right L)) where
  app X := w.T.insert q (t.act.app X)
  natural f := (insert_square q _ _ _ _ (t.act.natural f).symm).symm

end Display.Step

variable {ι : Type} [Fintype ι] {v d : ι → G}
variable (t : ∀ i, D.Step w (v i) (d i) z)
variable {P L : B.N} (q : ∀ i, Mor P (R.v (d i) ⊗ₒ L))

/-- Row natural transformation, inserting a family from one carrier to another. -/
def delta : AT
    (stack fun i => (D.slot (v i)).seq (w.T.right P))
    ((D.slot z).seq (w.T.right L)) where
  app X := bipro.desc fun i => ((t i).insert (q i)).app X
  natural f := by
    change bipro.map _ ≫ₐ _ = _
    rw [bipro.map_desc, bipro.desc_seq]
    exact congrArg _ (funext fun i => ((t i).insert (q i)).natural f)

/-- Evaluate a row on one atom by the passive insertion row price. -/
theorem bill_delta (hz : D.allowed z) (x : Atom B.N G) :
    bill ((delta t q).app (D.j (bead R e x))) =
      bill (e.eval.map (Insert.row (fun i => button R x (t i).grade) q)) := by
  let u {s : G} (a : D.allowed s) (p : B.N) :=
    ((w.T.right p).iso ((D.decoder a).iso x)).trans (w.move _ _)
  refine row_bridge _ _ _ (u hz L) (fun i => u (t i).start P) fun i => ?_
  have h := Display.Step.insert_square (q i)
    _ (w.interp (button R x (t i).grade)) _ _ ((t i).decode x)

  simp only [u, IsoA.trans_hom, Mor.seq_assoc]
  erw [← Mor.seq_assoc, h, Mor.seq_assoc, w.interp_insert]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Console
