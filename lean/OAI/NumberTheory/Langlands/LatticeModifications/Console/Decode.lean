module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Atom
public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Split

/-!
# Reading packet contexts singleton-by-singleton
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

variable {G : Type} [AddCommGroup G] {B : Bench} {W : Heart}
variable {R : Graded B.N G} {e : B.Eye W}

variable (R e)

abbrev box := pktAc R e.active
abbrev bead (x : Atom B.N G) := atom R e.active x

/-- Splitting of a context at a singleton input on spectator wires. -/
@[instance_reducible] def unpack (p : Pkt B.N G) (x : Atom B.N G) :
    BiproData (fun i => e.eval ((x.mul (p.term i)).val R)) :=
  { ((Pkt.sum R ((Pkt.single x).mul p) e.eval).reindex
    (show p.idx ≃ ((Pkt.single x).mul p).idx from
      ⟨fun i => ((),i), Prod.snd, fun _ => rfl, fun _ => rfl⟩)) with
    obj := context R e p (bead R e x) }

variable {R e}

theorem unpack_nat {x y} (f : Mor (bead R e x) (bead R e y))
    (p : Pkt B.N G) (i : p.idx) :
    (context R e p).map f ≫ₐ (unpack R e p y).proj i =
      (unpack R e p x).proj i ≫ₐ ((entry f).wr (p.term i)).eval := by
  change (Mat.wr f p).eval ≫ₐ e.eval.map
    (((Pkt.single y).mul p).proj R ((),i)) = _
  rw [Mat.eval_proj]
  apply sum_only ((),i)
  · erw [Mat.wr_same]
    rfl
  · rintro ⟨⟨⟩,j⟩ h
    erw [Mat.wr_ne, Ent.eval_zero, Mor.seq_zero]
    rintro rfl; exact h rfl

abbrev screenGrade (B : Bench) (v : G) : Pkt B.N G :=
  Pkt.atom v (tUnit B.N)

/-- Decoding at one grade. A coordinate choice, not required to be canonical. -/
structure Decoder (v : G) (E : AF (box R e) W.C) where
  iso (x) : IsoA (E (bead R e x)) (e.eval (rack R x v))
  nat {x y} (f : Mor (bead R e x) (bead R e y)) :
    E.map f ≫ₐ (iso y).hom = (iso x).hom ≫ₐ fire v (entry f)

def Decoder.pull {v : G} {E E' : AF (box R e) W.C} (d : Decoder v E) (u : AI E' E) :
    Decoder v E' where
  iso x := (u.app _).trans (d.iso x)
  nat f := by
    simp only [IsoA.trans_hom]
    rw [← Mor.seq_assoc, u.natural, Mor.seq_assoc, Mor.seq_assoc, d.nat]

private def first {C : Ac} {T : Unit → C} (q : BiproData T) :
    IsoA q.obj (T ()) where
  hom := q.proj ()
  inv := q.incl ()
  inv_hom := q.diag ()
  hom_inv := q.ext_out (by rintro ⟨⟩; rw [← Mor.seq_assoc, q.diag]; simp)

theorem Decoder.context (R : Graded B.N G) (e : B.Eye W) (v : G) :
    Nonempty (Decoder v (context R e (screenGrade B v))) := by
  let q := screenGrade B v
  let u (x) := (first (unpack R e q x)).trans
    ((e.eval.iso (rotate R x (q.term ()))).trans (e.eval.iso (tRUnit _)))
  refine ⟨⟨u, ?_⟩⟩
  intro x y f
  change _ ≫ₐ ((unpack R e q y).proj () ≫ₐ
    e.eval.map (rotate R y (q.term ())).hom ≫ₐ e.eval.map (tRUnit _).hom) = _
  erw [← Mor.seq_assoc, unpack_nat, Mor.seq_assoc, ← Mor.seq_assoc (Ent.eval _),
    rotate_fire, Mor.seq_assoc (e.eval.map _)]
  erw [e.active.wr_unit]
  simp only [u, IsoA.trans_hom, Mor.seq_assoc]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Console
