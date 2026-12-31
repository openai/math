module

public import OAI.NumberTheory.Langlands.UFrame.BlendNat

/-!
# Composing brew embeddings with a reindexing

Carrying passes through the reindexing: the two twin moves
witnessing it can themselves be reindexed.

-/

public section
namespace OAI.NumberTheory.Langlands.UFrame.Reindex
open scoped Ac
open Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J} (z : V.Reindex U)

private lemma twins_reindex (S : I → Store.{0}) (r : ∀ i, (S i).Region) (m n : ∀ i, (S i).Move)
    (h : (U.store S).Twins (U.cls r) (U.cls m) (U.cls n)) :
    (V.store (fun j => S (z j))).Twins
      (V.cls fun j => r (z j)) (V.cls fun j => m (z j)) (V.cls fun j => n (z j)) := by
  constructor
  · obtain ⟨ha,_⟩ := h
    ultra at ha
    ultra
    exact z.tendsto.eventually ha
  · obtain ⟨_,hi⟩ := h
    ultra at hi
    ultra
    exact z.tendsto.eventually hi

variable [Serre.Available.{0}] [Brew] [Blend]
  (P : I → Cloud)

lemma carry_brook {A : Cloud} {e : A.Emb (U.brew P)}
    {t} {r : ∀ i, (P i).S.Region}
    (h : e.Carries t (U.cls r)) :
    (e.seq (z.brook P)).Carries t (V.cls fun j => r (z j)) := by
  obtain ⟨x,y,m,n,a,h,hx,hy⟩ := h
  obtain ⟨m,rfl⟩ := U.cls_surjective m
  obtain ⟨n,rfl⟩ := U.cls_surjective n
  exact ⟨x,y,_,_,a,z.twins_reindex (fun i => (P i).S) r m n h,
    hx.seq (z.brook_move ..),hy.seq (z.brook_move ..)⟩

end OAI.NumberTheory.Langlands.UFrame.Reindex
