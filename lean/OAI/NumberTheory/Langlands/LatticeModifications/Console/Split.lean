module

public import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Spans

/-!
# Splitting a packet
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

variable {G : Type} [AddCommGroup G] {N C : Ac.{0}} [Tensor N]
variable (R : Graded N G) {F : AF N C} (A : Active F)

abbrev atom (x : Atom N G) : pktAc R A := Pkt.single x

set_option backward.isDefEq.respectTransparency.types false in
def split (p : Pkt N G) : BiproData (fun i => atom R A (p.term i)) where
  obj := p
  incl i := Mat.rows (fun _ => i) fun _ => Ent.id ..
  proj i := Mat.cols (fun _ => i) fun _ => Ent.id ..
  diag i := Mat.ext (by
    rintro ⟨⟩ ⟨⟩
    change ((Mat.rows _ _).seq (Mat.cols _ _)).at _ _ = (Mat.id _ _ _).at _ _
    rw [Mat.rows_seq_at, Ent.id_seq, Mat.cols_same, Mat.id_same]
    rfl)
  off := by
    intro i j h
    refine Mat.ext fun a b => ?_
    change ((Mat.rows _ _).seq (Mat.cols _ _)).at a b = 0
    rw [Mat.rows_seq_at, Ent.id_seq, Mat.cols_ne _ _ (Ne.symm h)]
  ext_out := by
    intro q f g h
    refine Mat.ext fun i j => ?_
    have e := congrArg (fun m : Mor (atom R A (p.term i)) q => Mat.at m () j) (h i)
    change ((Mat.rows _ _).seq f).at _ j = ((Mat.rows _ _).seq g).at _ j at e
    simpa only [Mat.rows_seq_at, Ent.id_seq] using e

theorem spans : Spans (atom R A) := by
  intro p
  let b := split R A p
  exact ⟨(Pkt.idx p).el, inferInstance, Pkt.term p, b.proj, b.incl, b.total⟩

variable {R A}

def entry {x y : Atom N G} (f : Mor (atom R A x) (atom R A y)) : Ent R A x y :=
  Mat.at f () ()

theorem entry_bijective (x y : Atom N G) :
    Function.Bijective (fun f : Mor (atom R A x) (atom R A y) => entry f) := by
  constructor
  · intro f g h
    exact Mat.ext (by rintro ⟨⟩ ⟨⟩; exact h)
  · intro f
    exact ⟨fun _ _ => f, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Console
