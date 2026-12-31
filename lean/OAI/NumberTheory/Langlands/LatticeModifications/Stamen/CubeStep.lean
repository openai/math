module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Drift
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Path
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeFire
import OAI.NumberTheory.Langlands.AcReassociation

/-! Cube is multiplication on loaded plates in the step -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Bench Cuisine Cache.Freight
open scoped Ac

variable [Serre.Available.{0}]
    {I : Type} {M : Machine I} {U : UFrame I} {q : Lamps M}
    (h : Hearth U q)

private lemma unfolds {X Y D : Batch M.N}
    (hx : Fits U q X) (hy : Fits U q Y) (hz : Fits U q (X.mul Y))
    (hd : Fits U q D) (f : Tape M D (X.mul Y))
    (g : Mor (wick h hx ⊗ₒ wick h hy) (wick h hd))
    (e : ∀ i, (M.bench i).F.map ((fiber U M.bench i).map g) ≫ₐ f.fire i =
      (M.bench i).F.map (M.mult i _ _)) :
    h.setting.see.map g ≫ₐ (peek h hd).inv ≫ₐ mealMap U q f = fuse h hx hy hz := by
  refine (peek h hz).hom_monic.cancel.mp ?_
  erw [fuse, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom,Mor.seq_aid]
  erw [mealMap, peek_naturality hd hz, IsoA.inv_hom_seq]
  change (plan U q).map _ (fire h hd) _ ≫ₐ _ = _
  erw [← ULPlan.map_seq]
  refine ULPlan.map_congr _ _ _ (fun i => ?_)
  exact ((q i).eye.map_seq ..).symm.trans (congrArg (q i).eye.map (e i))

lemma cube_step (s : Batch M.N) (v : Grain M.N) (x Y : Batch M.N)
    (hx : Fits U q (stack s v.box x)) (hy : Fits U q Y)
    (hz : Fits U q ((stack s v.box x).mul Y))
    (hd : Fits U q (stack s (load Y v).box x))
    (g : Mor (wick h hx ⊗ₒ wick h hy) (wick h hd))
    (eg : ∀ i, (fiber U M.bench i).map g = (gain s v (M.value Y) x i).hom) :
    h.setting.see.map g ≫ₐ (peek h hd).inv ≫ₐ mealMap U q (cube true Y s v x) =
      fuse h hx hy hz := by
  refine unfolds h hx hy hz hd _ _ fun i => ?_
  rw [eg]
  exact cube_fire true Y i s v x

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
