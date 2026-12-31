module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan

/-!
# Re-indexing scans on special.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space
variable {R : Roster} {D : Setting R} {S : Shape R} {r : Reed S}

lemma dry_dew {A} (x : r.Y A) : r.dry ((inv r.openDry).app x) = x := by
  change r.openDry.app _ = _
  rw [← comp_app,IsIso.inv_hom_id]
  rfl

def dewMap (r : Reed S) : r.Map r.layer.reed where
  f := inv r.openDry
  eqv := by
    refine ⟨le_rfl,fun _ => rfl,?_⟩
    intro A a x h
    refine r.dry_injective ?_
    rw [dry_dew]
    refine Eq.trans ?_ (r.openDry_equivariant.act ..).symm
    exact r.act.act_congr (Shape.Actor.lower_refl a).symm (dry_dew _).symm
  base x :=
    (r.dry_over _).symm.trans ((congrArg _ (dry_dew x)).trans (S.forget_refl _).symm)

def dew (p : Scan D r) : Scan D r.layer.reed :=
  (dewMap r).push p

lemma dry_pick (p : Scan D r) {A : R.Alg} [PerfectRing A R.p] (i : Inspector S A) (d) :
    r.dry ((dew p).pick i d) = p.pick i d :=
  dry_dew _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
