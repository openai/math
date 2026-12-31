module

public import OAI.NumberTheory.Langlands.Law.PortExtension
public import OAI.NumberTheory.Langlands.Law.VertexSketch

/-!
# Port tests indexed by tuples

Also `Fmt.fold`: covariant index change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {A B C D E : Ac.{0}} {α β : Type}

namespace Fmt

open Classical in
@[instance_reducible] def fold [Fintype α] (p : Fmt C α) (s : α → β) : Fmt C β :=
  ⟨p.src,p.tgt,fun j => ∑ i, if s i = j then p.arr i else 0⟩

theorem pair_fold [Fintype α] [Fintype β] (H : BiAF C B D) (p : Fmt C β)
    (q : Fmt B α) (s : α → β) :
    pair H p (q.fold s) = pair H ⟨p.src,p.tgt,p.arr ∘ s⟩ q := by
  classical
  let F (j) : Mor q.src q.tgt →+ Mor (H p.src q.src) (H p.tgt q.tgt) :=
    AddMonoidHom.mk' (H.map (p.arr j)) (H.map_add _)
  change (∑ j, F j (∑ i, if s i = j then q.arr i else 0)) = ∑ i, F (s i) (q.arr i)
  simp only [map_sum]
  rw [Finset.sum_comm]
  simp [apply_ite]

end Fmt

structure PortQuery (B : Ac.{0}) (α : Type) where
  n : ℕ
  key : Fin n → α
  coeff : Fmt B (Fin n)

abbrev Table (B : Ac.{0}) (α : Type) := ℝ × ℝ × (PortQuery B α → ℝ)

def table [Abel A] [Tensor A] [Measured A] (j : AF B A) (p : Fmt A α) : Table B α :=
  (len A p.src, len A p.tgt, fun t => (len A).rk (Fmt.pair (PortTarget.see j) (p.reindex t.key) t.coeff))

namespace PortTarget
variable [Abel A] [Tensor A] [Measured A]

def recordOf (P : PortTarget C B D) (p : Fmt C α) : Table B α :=
  (P.cost p.src, P.cost p.tgt, fun t => P.r (Fmt.pair P.H (p.reindex t.key) t.coeff))

theorem recordOf_reindex [Fintype β] (P : PortTarget C B D) (j : AF B A)
    (p : Fmt C β)
    (h : PortOver j (P.cost p.src) (P.cost p.tgt) (fun q => P.r (Fmt.pair P.H p q)))
    (s : α → β) : P.recordOf (p.reindex s) ∈ closure (Set.range (table j)) := by
  let g (x : ℝ × ℝ × (Fmt B β → ℝ)) : Table B α :=
    (x.1, x.2.1, fun t => x.2.2 (t.coeff.fold (s ∘ t.key)))
  have hg : Continuous g := continuous_fst.prodMk (continuous_snd.fst.prodMk <|
    continuous_pi (fun _ => (continuous_apply _).comp continuous_snd.snd))
  have m : Set.MapsTo g (Set.range fun p => port p j) (Set.range (table j)) := by
    rintro _ ⟨a,rfl⟩
    refine ⟨a.reindex s, Prod.ext rfl (Prod.ext rfl <| funext fun t => ?_)⟩
    exact congrArg (len A).rk (Fmt.pair_fold (see j) a t.coeff (s ∘ t.key)).symm
  have k := m.closure hg h
  refine Eq.mpr (congrArg (· ∈ closure (Set.range (table j))) ?_) k
  refine Prod.ext rfl (Prod.ext rfl <| funext fun t => ?_)
  exact congrArg (P.r) (Fmt.pair_fold P.H p t.coeff (s ∘ t.key)).symm

open Filter
open scoped Topology

theorem recordOf_mem [Nonempty α] (P : PortTarget C B D) (j : AF B A)
    (p : Fmt C α)
    (h : ∀ (n : ℕ) (s : Fin n → α), PortOver j (P.cost p.src) (P.cost p.tgt)
      (fun q => P.r (Fmt.pair P.H (p.reindex s) q))) :
    P.recordOf p ∈ closure (Set.range (table j)) := by
  classical
  have fin (T : Finset α) :
      ∃ k : α → α, (∀ a ∈ T, k a = a) ∧
        P.recordOf (p.reindex k) ∈ closure (Set.range (table j)) := by
    let a := Classical.ofNonempty (α := α)
    let S := insert a T
    let e := Fintype.equivFin ↥S
    let s i := (e.symm i).val
    let k (x : α) := e (if h : x ∈ S then ⟨x,h⟩ else ⟨a,Finset.mem_insert_self ..⟩)
    refine ⟨s ∘ k, ?_, P.recordOf_reindex j (p.reindex s) (h _ s) k⟩
    intro x hx
    simp [s,k, show x ∈ S from Finset.mem_insert_of_mem hx]
  choose k hk hm using fin
  have lim : Tendsto (fun T => P.recordOf (p.reindex (k T))) atTop (𝓝 (P.recordOf p)) := by
    unfold recordOf Fmt.reindex
    refine tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ?_)
    apply tendsto_pi_nhds.mpr
    intro q
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Finset.univ.image q.key)] with S hS
    have e (i) : k S (q.key i) = q.key i :=
      hk _ _ (hS (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    simp [Fmt.pair,e]
  exact isClosed_closure.mem_of_tendsto lim (Eventually.of_forall hm)

@[instance_reducible] def endos (X : C) : Fmt C (Mor X X) := ⟨X,X,id⟩

theorem endos_table (P : PortTarget C B D) (j : AF B A) (X : C)
    (p : Fmt A (Mor X X)) (h : table j p = P.recordOf (endos X)) :
    len A p.src = P.cost X ∧ len A p.tgt = P.cost X ∧
      P.Matches (see j) p.arr :=
  ⟨congrArg Prod.fst h, congrArg (·.2.1) h,
    fun n f q => congrArg (fun t => t.2.2 ⟨n,f,q⟩) h⟩

end PortTarget
end OAI.NumberTheory.Langlands.Law

