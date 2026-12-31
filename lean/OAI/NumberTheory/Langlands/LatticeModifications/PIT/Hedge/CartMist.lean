module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Swap.CartSwap
public import OAI.NumberTheory.Langlands.UFrame.StorageUltra
public import OAI.NumberTheory.Langlands.StorageCountable

/-! # Swapping along a mist -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge
open DG Filter
open scoped Ac

variable {I D : Type} [AddCommGroup D] {M : Machine I}
    {C : Ac.{0}} {H : Hedge M} (o : H.Open) {p : D → Prop}
    {v : (H.grove.seeds p).Trace C}

abbrev bankStore (H : Hedge M) := H.st.U.store (fun i => (M.bench i).S)

variable {a b : H.thread} (w : H.Voice v)
    (bank : ∀ᶠ i in H.st.U.f, (M.bench i).S.Bank (H.region i))
    (wt : ∀ i, (M.bench i).rank (a.1 i) = (M.bench i).rank (b.1 i))

include bank wt
private lemma fresh (r : ∀ i, (M.bench i).S.Region) (hr : ∀ i, (M.bench i).S.Tiny (r i)) :
    ∃ s : H.Swap a b, ∀ᶠ i in H.st.U.f,
      (M.bench i).s.Supports (H.region i \ r i) (s.atYear i).hom := by
  have aux i :
      ∃ e : IsoA ((M.bench i).F (a.1 i)) ((M.bench i).F (b.1 i)),
        (M.bench i).S.Bank (H.region i) →
          (M.bench i).s.Supports (H.region i \ r i) e.hom := by
    by_cases g : (M.bench i).S.Bank (H.region i)
    · obtain ⟨e,h⟩ := (M.bench i).iso_bank (g.sdiff (hr i)) (wt i)
      exact ⟨e,fun _ => h⟩
    · exact ⟨((M.bench i).iso (wt i)).some,fun h => False.elim (g h)⟩
  choose e k using aux
  exact ⟨⟨e,(bank.mono k).mono fun _ h => h.mono sdiff_le⟩,bank.mono k⟩

include w
lemma swaps :
    ∃ u : H.bankStore.Region → ∀ x,
         IsoA (v.obj ((o.carriage p).sit x a)) (v.obj ((o.carriage p).sit x b)),
      ∀ {x y} (e : (H.grove.seeds p).edge x y), ∀ᶠ j in H.bankStore.tails,
        v.say ((o.carriage p).edge e a) ≫ₐ (u j y).hom =
          (u j x).hom ≫ₐ v.say ((o.carriage p).edge e b) := by
  have tiny j : ∃ r, (∀ i, (M.bench i).S.Tiny (r i)) ∧
      (H.bankStore.Tiny j → H.st.U.cls r = j) := by
    by_cases h : H.bankStore.Tiny j
    · obtain ⟨r,l,t⟩ := H.st.U.store_tiny_lift _ h
      exact ⟨r,t,fun _ => l⟩
    · exact ⟨fun _ => ⊥,fun i => (M.bench i).S.tiny_bot,fun l => (h l).elim⟩
  choose r t k using tiny
  choose s m using fun j => fresh bank wt (r j) (t j)
  refine ⟨fun j => (s j).turn o w, ?_⟩
  intro x y e
  choose z ti g using fun i => (M.bench i).s.exists_tiny ((H.grove.shoot p e).val i).arr
  have tz : H.bankStore.Tiny (H.st.U.cls z) := Eventually.of_forall ti
  filter_upwards [tz.eventually_le,H.bankStore.eventually_tiny] with j le tj
  apply (s j).natural o w
  have lt : ∀ᶠ i in H.st.U.f, z i ≤ r j i := by
    change H.st.U.cls z ≤ H.st.U.cls (r j)
    rwa [k j tj]
  filter_upwards [lt,m j] with i l h
  exact ((g i).mono l).commute (h.seq ((M.bench i).s.supports_passive _ _))
    disjoint_sdiff_self_right

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge
