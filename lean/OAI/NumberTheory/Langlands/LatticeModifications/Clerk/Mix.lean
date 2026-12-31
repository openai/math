module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Pinned.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Swap
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Mass of an audience batch

Choice of a common marker. One can obtain a pinned common
marker even if the badge furnished one without a stock witness
because each year your packet is empty!
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter PIT Supply Custodian
open scoped Topology Ac

variable {I : Type} {M : Machine I} {p : Lamps M}

private lemma into {K : Kit} {A : Tokens} {m n : Marker}
    (f : K.Marked A m) (g : K.Marked A n) (e : m.slots = n.slots) :
    m.word ⊆ n.word := by
  intro t h
  by_contra k
  obtain ⟨i,hi,rfl⟩ := Marker.mem_word.mp h
  have w : n.token i ∈ n.word := Marker.token_mem (e ▸ hi)
  have l : n.token i ∉ m.word := by
    intro b
    obtain ⟨j,_,e⟩ := Marker.mem_word.mp b
    obtain rfl : j = i := congrArg Token.slot e
    exact k (e.symm ▸ w)
  exact lt_asymm (f.before _ (Finset.mem_sdiff.mpr ⟨g.subset w,l⟩) _ h)
    (g.before _ (Finset.mem_sdiff.mpr ⟨f.subset h,k⟩) _ w)

variable {r : PIT.Station I} {x : Qty} {a : Batch M.N}

def Sticks (r : PIT.Station I) (a : Batch M.N) (m : I → Marker) : Prop :=
  ∀ᶠ i in r.U.f, ∀ j, (r.K i).Marked (word ((a i).term j)) (m i)

lemma Audience.pinned (z : Audience r x a) (stock : ∃ m, Pinned r m) :
    ∃ m, Pinned r m ∧ Sticks r a m := by
  by_cases e : ∀ᶠ i in r.U.f, Nonempty (a i).idx
  · obtain ⟨m,g⟩ := z.2
    have h : ∀ᶠ i in r.U.f, (m i).word ⊆ a.use i := by
      filter_upwards [e,g] with i he hg t ht
      obtain ⟨j⟩ := he
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,(hg.1 j).subset ht⟩
    exact ⟨m,⟨g.mono (fun _ k => k.2.1.1),g.mono (fun _ k => k.2.2),
      z.1.allowed.mono h,z.1.spare.mono h⟩,g.mono fun _ => And.left⟩
  · obtain ⟨m,g⟩ := stock
    exact ⟨m,g,(r.U.ultra.eventually_not.mpr e).mono fun _ h j => (h ⟨j⟩).elim⟩

lemma Audience.mass (z : Audience r x a) {m} (p : Pinned r m) (v : Sticks r a m) :
    ∃ c : ℝ, 0 ≤ c ∧
      Tendsto (fun i => ∑ j, (M.bench i).rank ((a i).term j).aux * (r.s i).unit (m i))
        r.U.f (𝓝 c) := by
  obtain ⟨t,b⟩ := z.1.markers
  let α i := ∑ j, (M.bench i).rank ((a i).term j).aux * (r.s i).unit (m i)
  have mc : Set.Icc 0 t ∈ r.U.ultra.map α := by
    change ∀ᶠ i in r.U.f, α i ∈ _
    filter_upwards [p.slot,v,b] with i hm hv hb
    obtain ⟨n,hn,l⟩ := hb
    constructor
    · exact Finset.sum_nonneg fun _ _ => mul_nonneg ((M.bench i).rank_nonneg _)
        ((r.s i).unit_pos _).le
    · refine Eq.trans_le (Finset.sum_congr rfl (fun j _ => ?_)) l
      have e : (m i).slots = (n j).slots := hm.trans (hn j).2.1.symm
      have h := Finset.Subset.antisymm
        (into (hv j) (hn j).1 e)
        (into (hn j).1 (hv j) e.symm)
      unfold Scale.unit
      rw [h]
  obtain ⟨c,hc,h⟩ := isCompact_Icc.ultrafilter_le_nhds' _ mc
  exact ⟨c,hc.1,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
