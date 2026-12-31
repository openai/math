module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Viewport
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StepTurn
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Rewind
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MixerLamp

/-! # Replay carries room to room -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio

open Ocarina
open scoped Ac

variable [Serre.Available.{0}] {I D ι : Type} [AddCommGroup D] {M : Machine I}

omit [Serre.Available] in
private lemma replay {i : I} {a b : Batch M.N} {A}
    {k : Mor (M.wire i (a i) ⊗ₒ A) (M.wire i (b i))}
    (h : M.Rewinds i (a i) (b i) A k)
    (l : Lamps M) (v : (l i).Bright) (P : Plate l) :

    ((l i).eval.map k).push ((l i).wr (P.claim (Office.forms M a) i) A) =
      P.claim (Office.forms M b) i := by
  apply h.packet v P
  intro j k e
  exact congrArg (Office.file M i) (congrArg undeg e)

variable [Rollout.Tools]
  {F : Folio M D ι} {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {k : Bench.Cart M.bench N}
  (o : Office M D) (full : ∀ i, (o.lamp i).Full) (v : F.hedge.Open)
  (g : ∀ i, Piper (o.lamp i) (k.take i))

open Orchestra

local notation "r" => v.cart F.eff k

include full in
theorem fold_room (x a) (p : F.Token) (j : Bool) :
    ((score o.mask v g).go F.U x a p).hom.push
      ((((motors g).radio F.U).atKey a).sub
        (o.airRoom F.hedge.st (F.bill.plate x p.val) j)) =
      o.airRoom F.hedge.st (F.bill.plate ((r).sit x a) p.val) j := by
  refine Eq.trans ((score ..).fold F.U x a p (o.room (F.bill.plate x p.val) j)) ?_
  unfold Office.airRoom
  apply congrArg (air F.hedge.st o.lamp).fuse.cut
  funext i
  have bright : (o.lamp i).Bright := ⟨(full i).rich⟩
  erw [bright.cyl_eq]
  exact replay (a := F.box x p) (b := F.box ((r).sit x a) p)
    (Rollout.rewinds_step M i (F.stamp.batch i) (x.1.val.atom i)
      (k.take i a) (p.val.box i)) o.lamp bright (o.rate (F.bill.plate x p.val) j)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
