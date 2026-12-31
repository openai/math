module

public import OAI.NumberTheory.Langlands.Law.PortExtension
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
import OAI.NumberTheory.Langlands.Law.PortTable
import OAI.NumberTheory.Langlands.Law.Step
import OAI.NumberTheory.Langlands.Law.Net
import OAI.NumberTheory.Langlands.BiproDefs

/-!
# The local-to-global lemma for port tests

By closure each vertex, with **all** its endomorphisms, admits a
realization in some step. Matrix tests force composition on such a
realization; one can then extend over the retracts. This suffices as
the approximation target tests only finitely many vertices at a time.
-/

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac Topology
open Filter PortTarget

variable [Serre.Available.{0}] {A B C D : Ac.{0}}
  [Abel A] [Measured A] [Tensor A] [TensorMeasured A]

theorem table_step {α : Type} (j : AF B A) (t : Table B α)
    (h : t ∈ closure (Set.range (table j))) :
    ∃ (I : Type) (U : UFrame I) (p : Fmt (Step U A) α),
      table (j.seq (U.rankedDiag A)) p = t := by
  obtain ⟨I,U,d,-,v⟩ := net_ci h
  let p : Raw (U.ranked (fun _ => A)) α :=
    .of_seq d (ok_of_tendsto _ ((continuous_fst.tendsto t).comp v))
      (ok_of_tendsto _ ((continuous_snd.fst.tendsto t).comp v))
  refine ⟨I,U,p.top,tendsto_nhds_unique ?_ v⟩
  have r := U.ranked_transfers (fun _ => A)
  refine (r p.src).prodMk_nhds ((r p.tgt).prodMk_nhds (tendsto_pi_nhds.mpr ?_))
  intro q
  let x : Raw (U.ranked (fun _ => A)) (Fin q.n) :=
    ⟨p.src,p.tgt,fun i => p.arr i ∘ q.key⟩
  exact x.rk_pair (.const U (q.coeff.map j))

theorem approx_endos (P : PortTarget C B D) (j : AF B A)
    (e : IsoA (j P.u) (tUnit A))
    (hp : ∀ (X : C) (n : ℕ) (f : Fin n → Mor X X),
      PortOver j (P.cost X) (P.cost X) (fun q => P.r (Fmt.pair P.H ⟨X,X,f⟩ q))) :
    P.sample.Approx j := by
  apply Sample.approx_of_sketch
  intro s
  let X := bipro (fun Y : s => (Y.val : C))
  obtain ⟨I,U,p,t⟩ := table_step _ _
    (P.recordOf_mem j (endos X) (hp X))
  obtain ⟨hs,ht,hm⟩ := P.endos_table _ _ p t
  obtain ⟨R,h⟩ := toSketch (P := P) (j := j.seq (U.rankedDiag A)) (X := X)
    ((U.rankedDiag A).iso e) hm hs ht s
    (fun Y hy => ⟨_,_,bipro.incl_proj Subtype.val (⟨Y,hy⟩ : s)⟩)
  exact ⟨I,U,R,fun Y hy => by rw [h]; exact hy⟩

public theorem provePortExtension : PortExtension where
  extend j u e H r hr hp := by
    obtain ⟨l,h,-,eq⟩ := (approx_endos ⟨H,r,hr,u⟩ j e hp).extend
    exact ⟨l,h,congrFun eq⟩

public theorem provePortCriterion : PortCriterion :=
  @portCriterion_of_extension provePortExtension

end OAI.NumberTheory.Langlands.Law

