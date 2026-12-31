module

public import OAI.NumberTheory.Langlands.LawRaw
public import OAI.NumberTheory.Langlands.UFrame.Moves

/-! # Transfer for paired tests on strict formats -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [Serre.Available.{0}] (P : ULPlan U C)

theorem ULPlan.map_finset_sum {α : Type*} (X Y : P.cat) (s : Finset α)
    (f : ∀ i, α → Mor (X.rep i) (Y.rep i)) :
    P.map X Y (fun i => ∑ a ∈ s, f i a) = ∑ a ∈ s, P.map X Y (fun i => f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp only [Finset.sum_insert h, P.map_add, ih]

open Law
variable {α : Type} {P}

section
variable [∀ i, SemTensor (C i)] [P.full.MulClosed] [P.Monoidal] [Fintype α]

theorem Law.Raw.map_pair (p q : Raw P α) :
    P.map (p.src ⊗ₒ q.src) (p.tgt ⊗ₒ q.tgt)
        (fun i => Fmt.pair (tensorBi _) (p.val i) (q.val i)) =
      Fmt.pair (tensorBi _) p.top q.top := by
  change P.map (p.src ⊗ₒ q.src) (p.tgt ⊗ₒ q.tgt) (fun i => ∑ a, p.arr i a ⊗ₐ q.arr i a) = _
  rw [P.map_finset_sum]
  exact Finset.sum_congr rfl fun a _ =>
    P.map_tensor p.src p.tgt q.src q.tgt (fun i => p.arr i a) (fun i => q.arr i a)

theorem ULPlan.Transfers.rk_pair
    {G : Type*} [AddCommMonoid G] [PartialOrder G] [TopologicalSpace G]
    {k : ∀ i, Length (C i) G} {L : Length P.cat G} (h : P.Transfers k L)
    (p q : Raw P α) :
    Tendsto (fun i => (k i).rk (Fmt.pair (tensorBi _) (p.val i) (q.val i))) U.f
      (𝓝 (L.rk (Fmt.pair (tensorBi _) p.top q.top))) := by
  rw [← p.map_pair]
  exact h.rk ..

end

namespace Law.Raw

variable [∀ i, Measured (C i)]

@[instance_reducible] def of_seq (p : ∀ i, Fmt (C i) α)
    (hs : (U.ranked C).ok fun i => (p i).src)
    (ht : (U.ranked C).ok fun i => (p i).tgt) : Raw (U.ranked C) α :=
  ⟨⟨_,hs⟩,⟨_,ht⟩,fun i => (p i).arr⟩

theorem of_seq_val (p : ∀ i, Fmt (C i) α) (hs ht) (i : I) :
    (of_seq (U := U) p hs ht).val i = p i := rfl

variable {A : Ac.{0}} [Abel A] [Measured A]

@[instance_reducible] def const (U : UFrame I) (p : Fmt A α) :
    Raw (U.ranked (fun _ => A)) α :=
  ⟨U.rankedDiag A p.src, U.rankedDiag A p.tgt, fun _ => p.arr⟩

theorem const_top (p : Fmt A α) :
    (const U p).top = p.map (U.rankedDiag A) := rfl

theorem const_val (p : Fmt A α) (i : I) :
    (const U p).val i = p := rfl

variable {J : Type} {V : UFrame J}

@[instance_reducible] def reindex (p : Raw (U.ranked C) α) (r : V.Reindex U) :
    Raw (V.ranked fun j => C (r j)) α :=
  ⟨r.ranked C p.src, r.ranked C p.tgt, fun j => p.arr (r j)⟩

theorem reindex_top (p : Raw (U.ranked C) α) (r : V.Reindex U) :
    (p.reindex r).top = p.top.map (r.ranked C) := by
  unfold reindex top Fmt.map
  congr 1
  funext a
  exact (r.ranked_map C p.src p.tgt (fun i => p.arr i a)).symm

theorem reindex_val (p : Raw (U.ranked C) α) (r : V.Reindex U) (j : J) :
    (p.reindex r).val j = p.val (r j) := rfl

theorem rk_pair [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)] [Fintype α]
    (p q : Raw (U.ranked C) α) :
    Tendsto (fun i => (len (C i)).rk (Fmt.pair (tensorBi _) (p.val i) (q.val i))) U.f
      (𝓝 ((len _).rk (Fmt.pair (tensorBi _) p.top q.top))) :=
  (U.ranked_transfers C).rk_pair p q

end Law.Raw
end OAI.NumberTheory.Langlands
