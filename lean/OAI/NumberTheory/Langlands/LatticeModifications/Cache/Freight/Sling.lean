module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StepTurn
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.TurnSpindle

/-! # Splicing a seed spectator into a payload -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


variable (s : Batch M.N) (v : Grain M.N) (a : ∀ i, M.N i) (x : Batch M.N)

def sling :
    Rib (stack s (v.wr a).box x) ((stack s v.box x).mul (.pure a)) :=
  (((uncuff v a).wl s).wr x).trans (shiftR _ _ _ _)

abbrev gain (i) :
    IsoA (M.value (stack s v.box x) i ⊗ₒ a i) (M.value (stack s (v.wr a).box x) i) :=
  Rollout.step M i (s i) (v.atom i) (a i) (x i)

theorem turn_gain_reel (i) (j) :
    let p := stack s v.box x i
    let q := p.mul (.atom 0 (a i))
    M.into i p j ▷ₐ a i ≫ₐ (gain s v a x i).hom ≫ₐ (M.reel i ((sling s v a x).val i)).hom =
      M.turn i (a i) (p.term j) (q.term (j,())) (add_zero _).symm (.refl _) ≫ₐ
        M.into i q (j,()) := by
  intro p q
  rw [← Mor.seq_assoc]
  erw [Rollout.into_step M i (s i) (v.atom i) (a i) (x i) j]
  erw [Mor.seq_assoc, Machine.into_reel, ← Mor.seq_assoc, Machine.turn_spindle]
  let d := ((sling s v a x).val i).iso j
  exact congrArg (fun k => M.turn i (a i) (p.term j) (q.term (j,())) (add_zero _).symm k ≫ₐ _)
    (show d.symm.trans d = IsoA.refl _ from IsoA.ext d.inv_hom)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight
