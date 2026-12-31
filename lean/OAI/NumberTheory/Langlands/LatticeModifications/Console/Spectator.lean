module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Insert
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Removing input spectators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

variable {G : Type} [AddCommGroup G] {B : Bench} {W : Heart}
variable {R : Graded B.N G} {e : B.Eye W}
open Supply

private theorem bill_left (w : e.Power) (X : B.N) {Y Z} (f : Mor Y Z) :
    bill (e.eval.map (X ◁ₐ f)) = B.rank X * bill (e.eval.map f) := by
  have s : bill (e.eval.map (X ◁ₐ f)) = bill (e.eval.map (f ▷ₐ X)) :=
    bill_bridge _ _ (e.eval.iso (tBraid X Y)) (e.eval.iso (tBraid X Z)) (by
      change _ ≫ₐ e.eval.map _ = e.eval.map _ ≫ₐ _
      rw [← e.eval.map_seq, tBraid_nat, e.eval.map_seq])
  rw [s, ← bill_scale (w.scales X)]
  exact (bill_bridge _ _ (w.move Y X) (w.move Z X) (w.m.natural f (aid X))).symm

variable {ι : Type} [Fintype ι]

private theorem bill_spectator (w : e.Power)
    (X : B.N) {Y Z : ι → B.N} {U P L}
    (f : ∀ i, Mor (Y i ⊗ₒ Z i) U) (q : ∀ i, Mor P (Z i ⊗ₒ L)) :
    bill (e.eval.map (Insert.row
      (fun i => (tAssoc ..).hom ≫ₐ X ◁ₐ f i) q)) =
      B.rank X * bill (e.eval.map (Insert.row f q)) := by
  rw [← bill_left w]
  let j := (bipro.iso fun i => tAssoc X (Y i) P).trans
    ((tLeft X).biproIso (fun i => Y i ⊗ₒ P)).symm
  refine bill_bridge _ _ (e.eval.iso j) (e.eval.iso (tAssoc ..)) ?_
  change _ ≫ₐ e.eval.map _ = e.eval.map _ ≫ₐ _
  rw [← e.eval.map_seq, ← e.eval.map_seq]
  apply congrArg
  refine bipro.ext_out fun i => ?_
  change _ = _ ≫ₐ j.hom ≫ₐ (tLeft X).map _
  simp only [Insert.row, j, IsoA.trans_hom, IsoA.symm_hom, bipro.iso_hom,
    Mor.seq_assoc, bipro.incl_map_seq, bipro.incl_desc_seq]
  erw [(tLeft X).incl_biproIso_inv_seq (fun i => Y i ⊗ₒ P)]
  rw [← (tLeft X).map_seq, bipro.incl_desc]
  unfold Insert.one
  change _ = _ ≫ₐ X ◁ₐ _
  strings

variable {D : Display R e} {w : e.Power} {z : G} {v d : ι → G}

/-- Bill the row at one packet summand. `a,b` explicit to simplify
comparison to a token-book row. -/
theorem bill_bead (t : ∀ i, D.Step w (v i) (d i) z) (hz : D.allowed z)
    {P L : B.N} (q : ∀ i, Mor P (R.v (d i) ⊗ₒ L)) (x : Atom B.N G)
    (a : ι → G) (b : G) (ha : ∀ i, x.g + v i = a i) (hb : x.g + z = b)
    (h : ∀ i, a i + d i = b) :
    bill ((delta t q).app (D.j (bead R e x))) =
      B.rank x.aux * bill (e.eval.map (Insert.row (fun i => R.mul (h i)) q)) := by
  obtain rfl : a = _ := (funext ha).symm
  subst b
  rw [bill_delta _ _ hz]
  exact bill_spectator w _ (fun i => R.mul (h i)) q

end OAI.NumberTheory.Langlands.LatticeModifications.Console
