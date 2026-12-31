module

public import OAI.NumberTheory.Langlands.Substrate
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts

/-!
# Selector policy

In Boolean algebra, the pairs (U,v) with Selects U v form the graph of a
partial function. This uses density of white sightings on the twist of Q.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch

open Langlands

open Langlands.AG Space _root_.CategoryTheory
variable {R : Roster} {S : Shape R} {c : S.Center} {T : Trait S} {n : ℕ+}
  {O : Layer S}
variable (L : c.Latch T n)
  {D : Setting R} (r : Reading D O)
  {h : L.level ≤ O.level} (a : Charted O.sp)

include a in
lemma exists_rat {v : Set (L.cloak.Q.twist O.reed h).space.Pt}
    (cv : IsClopen v) (ne : v.Nonempty) :
    ∃ y, ratPt y ∈ v := by
  let f := (L.cloak.Q.twist O.reed h).map
  obtain ⟨U,b,p,s⟩ := a.atlas
  have qp : PerfectQP (pb f b) :=
    L.cloak.adornQ.proper.rep
      ((pb.isPullback f b).paste_horiz (L.cloak.Q.twist_pullback h)) p.1
  have surj : Function.Surjective (ptMap (pb.fst f b)) :=
    fun x => by
      change x ∈ Set.range _
      rw [(pb.isPullback f b).range_ptMap]
      exact s _
  obtain ⟨y,hy⟩ := qp.exists_ratPt
    (cv.isOpen.isLocallyClosed.preimage (continuous_ptMap (pb.fst f b)))
    (ne.preimage surj)
  exact ⟨(pb.fst f b).app y, by rw [←ptMap_ratPt]; exact hy⟩

namespace Selects
lemma empty : L.Selects r h ∅ ∅ where
  clopen := isClopen_empty
  stable := GD.stable_empty _
  test _ _ _ _ _ := by simp

variable {L r} {U V : Set D.Stone}
  {v w : Set (L.cloak.Q.twist O.reed h).space.Pt}

lemma union (p : L.Selects r h U v) (q : L.Selects r h V w) :
    L.Selects r h (U ∪ V) (v ∪ w) where
  clopen := p.clopen.union q.clopen
  stable := p.stable.union q.stable
  test y b d i e := or_congr (p.test y b d i e) (q.test y b d i e)

lemma compl (p : L.Selects r h U v) : L.Selects r h Uᶜ vᶜ where
  clopen := p.clopen.compl
  stable := p.stable.compl
  test y b d i e := not_congr (p.test y b d i e)

include a

lemma mono (p : L.Selects r h U v) (q : L.Selects r h V w)
    (s : U ⊆ V) : v ⊆ w := by
  intro z hz
  by_contra hw
  obtain ⟨y,yv,yw⟩ := L.exists_rat a (p.clopen.inter q.clopen.compl) ⟨z,hz,hw⟩
  obtain ⟨b,d,i,e⟩ := L.white_exists r y
  exact yw ((q.test y b d i e.symm).mpr (s ((p.test y b d i e.symm).mp yv)))

lemma unique (p : L.Selects r h U v) (q : L.Selects r h U w) : v = w :=
  (p.mono a q .rfl).antisymm (q.mono a p .rfl)

lemma disjoint (p : L.Selects r h U v) (q : L.Selects r h V w)
    (s : Disjoint U V) : Disjoint v w := by
  have e := p.mono a q.compl (fun _ hd => Set.disjoint_left.mp s hd)
  exact Set.disjoint_left.mpr fun _ hz => e hz

end Selects
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
