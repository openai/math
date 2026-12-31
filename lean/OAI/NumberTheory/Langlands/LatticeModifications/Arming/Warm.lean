module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arming.Entry
public import OAI.NumberTheory.Langlands.TensorTransformations
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Use another horizontal category via an inclusion. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Arming

set_option autoImplicit false
open Pair.Illum Law
open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

private lemma rote_ai {A C : Ac.{0}} [Tensor A] [Abel C] [Measured C]
    {F : AF A C} {d : Active F}
    {r s : TFun N A} (e : AI s.toAF r.toAF) (h : d.Rote r) : d.Rote s := by
  intro x n g
  suffices (fun q => (len C).rk (d.trial s g q)) =
      (fun q => (len C).rk (d.trial r g q)) by
    rw [this]
    exact h n g
  funext q
  let a (y : N) := F.iso ((tLeft x).iso (e.app y))
  refine (len C).respectsSplit.sq (a _) (a _) ?_
  rw [Active.trial, Active.trial, Mor.sum_seq, Mor.seq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ ≫ₐ F.map (x ◁ₐ (e.app _).hom) =
    F.map (x ◁ₐ (e.app _).hom) ≫ₐ _
  rw [Mor.seq_assoc, ← F.map_seq, ← wl_seq, e.natural,
    wl_seq, F.map_seq, ← Mor.seq_assoc, d.wr_natural, Mor.seq_assoc]

variable [Serre.Available.{0}] [DG.Db.Law]

public theorem Entry.widen {f f' : Starlight} {i : TFun N f.H} {i' : TFun N f'.H}
    (m : Entry f i (.id _)) (target : Entry f' i' (.id _))
    {j : TFun f.H f'.H} (sc : j.Scales 1) (e : TI (i.seq j) i') :
    Entry f' i j := { m with
  scale := sc
  external := by
    rw [TFun.External, observe_iso (.refl _) e.toAI]
    exact target.external
  greeting := by
    refine ⟨?_, m.greeting.join, rote_ai e.toAI ?_⟩
    · exact fun x => (sc.len_eq (i x)).trans (m.greeting.len x)
    · exact target.greeting.rote }

end OAI.NumberTheory.Langlands.LatticeModifications.Arming
