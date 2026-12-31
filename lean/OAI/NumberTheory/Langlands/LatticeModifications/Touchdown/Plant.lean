module

public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Lithe
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Patch

/-!
# The budget policy supports seed regrowth
Adapted from `PIT.Hedge.Soil`, with trimmed inventory.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Touchdown

open Supply Filter

open PIT
variable {I : Type} {M : Machine I} {H : Hedge M} {l : I → Lane}

theorem replenish
    (h : Leading H.st.U H.st.K H.st.F l) (r : HasRole H.st.U H.roles)
    {A} (u : H.Using A) (w) (p : H.st.F.supports w) :
    ∃ x m, H.Red x m A ∧ x.width = w ∧
      (∀ᶠ i in H.st.U.f, Saves (l i) (x.w i) ∧ x.year i = w) := by
  obtain ⟨j,q,f⟩ := r.supply h.1
  let b i := (A i).nextBatch + H.st.batch
  have g : Supply.Pocket H.st.U l b :=
    (h.nextBatch u.spare.batchSpare u.valid).add_const h.1 _
  have late := h.later u.valid
    (g.le.mono fun _ e => ⟨Nat.le_add_right _ _,e⟩) q.le
  have d := h.drawer g q f
  let z i := load (l i) (b i) (j i) H.st.F w
  let m i := (l i).marker H.st.F (b i) (j i)
  let x : Aglet I := ⟨fun i => z i ∪ (m i).word,w⟩
  obtain ⟨uz,k⟩ := load_spec d (Wallet.const h.1 p)
  have um := (d.marker h.1).1
  have n := marker_mini d h.1
  have ok : ∀ᶠ i in H.st.U.f,
      (H.st.K i).Before (A i) (x.w i) ∧
      (H.st.K i).Marked (x.w i) (m i) ∧
      Saves (l i) (x.w i) ∧ x.year i = w := by
    filter_upwards [g.le,q.le,k,n,late] with i bl jl k n a
    have e : (H.st.K i).Before (z i) (m i).word :=
      Lane.unmarked_before (k.1.trans mini_sub) k.2.1 _ _ 0
    have v := Finset.union_subset k.1 n
    refine ⟨a.mono le_rfl (v.trans mini_sub), e.marked,
      ⟨_,bl,_,jl,v⟩,?_⟩
    change (z i ∪ (m i).word).width = _
    rw [Tokens.width_union e.disjoint, Marker.width, add_zero]
    exact k.2.2
  refine
    ⟨x,m,⟨⟨uz.union um,(Approaches.const p).congr (ok.mono fun _ e => e.2.2.2.symm)⟩,
      ok.mono (fun _ e => e.1), ?_⟩,rfl,ok.mono fun _ e => e.2.2⟩
  exact ok.mono fun _ e => ⟨Lane.marker_for .., fun _ => Nat.le_add_left .., e.2.1⟩

def patch (h : Leading H.st.U H.st.K H.st.F l) (e : Lithe H.st.U l)
    (g : Inflating H.st.U H.st.K) (r : HasRole H.st.U H.roles) :
    H.Patch (fun x => Budget H.st.U l x.w) where
  add _ _ x y _ := x.union y
  inflate := g
  ad i := Saves (l i)
  fill := replenish h r
  const _ k := budget_of_saves h.1 e (k.mono fun _ z => z.1)
  slack _ N t := ⟨N,t,.of_forall (fun _ => le_rfl),fun _ _ k =>
    budget_of_saves h.1 e (k.mono fun _ z => z.1)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Touchdown
