module

public import OAI.Topology.Langlands.CompactOpen
public import OAI.NumberTheory.Langlands.Plaques.PlaqueDefs

/-!
# Fundamental domains for changing levels
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Plaques

open Topology.Langlands

open MeasureTheory Filter Set _root_.Topology MulOpposite

variable {D J : Type*} [Group J] [MulAction Jᵐᵒᵖ D]

/-- Saturation by a subgroup. -/
def flood (U : Subgroup J) (b : Set D) : Set D :=
  {d | ∃ j ∈ U, op j • d ∈ b}

lemma subset_flood (U : Subgroup J) (b : Set D) : b ⊆ flood U b :=
  fun _ hd => ⟨1,U.one_mem,by simpa⟩

variable {U V : Subgroup J} {b c : Set D} {O : Set J}

lemma mem_flood {d : D} : d ∈ flood U b ↔ ∃ j ∈ U, op j • d ∈ b := Iff.rfl

lemma Fixed.memFD (h : Fixed U b) {j : J} (hj : j ∈ U) (d : D) :
    op j • d ∈ b ↔ d ∈ b :=
  show d ∈ (op j • ·) ⁻¹' b ↔ _ by rw [h j hj]

lemma Fixed.flood_sub (h : Fixed U b) (hc : c ⊆ b) : flood U c ⊆ b := by
  rintro d ⟨j,hj,hd⟩
  exact (h.memFD hj d).mp (hc hd)

lemma fixed_flood (U : Subgroup J) (b : Set D) : Fixed U (flood U b) := by
  intro j hj
  ext d
  rw [mem_preimage, mem_flood, mem_flood]
  constructor
  · rintro ⟨k,hk,hd⟩
    exact ⟨j*k,U.mul_mem hj hk,by simpa [mul_smul]⟩
  · rintro ⟨k,hk,hd⟩
    exact ⟨j⁻¹*k,U.mul_mem (U.inv_mem hj) hk,by simpa [mul_smul]⟩

/-- Neighbor condition. -/
structure Patrol (U : Subgroup J) (O : Set J) : Prop where
  sub : (U : Set J) ⊆ O
  stable : ∀ {i}, i ∈ U → ∀ {j}, j ∈ O → ∀ {k}, k ∈ U → i * j * k ∈ O

lemma Patrol.indep_flood (h : Patrol U O) (hVU : V ≤ U)
    (hb : Independent (O \ V) b) : Independent (O \ U) (flood U b) := by
  intro j hj
  rw [disjoint_left]
  rintro d ⟨i,hi,hd⟩ ⟨k,hk,hdk⟩
  apply disjoint_left.mp (hb (i⁻¹*j*k) ⟨h.stable (U.inv_mem hi) hj.1 hk, ?_⟩) hd
  · rw [mem_preimage]
    simpa [mul_smul]
  · intro h'
    apply hj.2
    simpa using U.mul_mem hi (U.mul_mem (hVU h') (U.inv_mem hk))

variable [TopologicalSpace J] {P : Plaques J D}

structure Coin (P : Plaques J D) (U : Subgroup J) (O : Set J) (b : Set D) : Prop where
  small : b ∈ P.small
  fixed : Fixed U b
  indep : Independent (O \ U) b

lemma coin_empty (P : Plaques J D) (U : Subgroup J) (O : Set J) : P.Coin U O ∅ :=
  ⟨P.ring.empty_mem, fun _ _ => rfl, fun _ _ => disjoint_empty _⟩

lemma Coin.of_subset (hb : P.Coin U O b) (h : c ⊆ b) (hc : c ∈ P.large)
    (hf : Fixed U c) : P.Coin U O c :=
  ⟨P.mono hc hb.small h, hf, fun j hj => (hb.indep j hj).mono h (preimage_mono h)⟩

lemma Coin.inter (hb : P.Coin U O b) (hc : c ∈ P.large)
    (hf : Fixed U c) : P.Coin U O (b ∩ c) :=
  hb.of_subset inter_subset_left (P.alg.inter_mem (P.sub hb.small) hc) (fun j hj => by
    rw [preimage_inter, hb.fixed j hj, hf j hj])

lemma Coin.sdiff (hb : P.Coin U O b) (hc : c ∈ P.large)
    (hf : Fixed U c) : P.Coin U O (b \ c) :=
  hb.inter (c:=cᶜ) (P.alg.compl_mem hc) (fun j hj => by rw [preimage_compl, hf j hj])

variable [IsTopologicalGroup J]

lemma flood_small (hU : IsCompact (U : Set J)) (hb : b ∈ P.small) :
    flood U b ∈ P.small := by
  classical
  let f (j : J) := (op j • ·) ⁻¹' b
  have hs (j : J) : {k | f k = f j} ∈ 𝓝 j := by
    have tc : Tendsto (fun k => j⁻¹*k) (𝓝 j) (𝓝 1) := by
      simpa using (show Continuous (fun k => j⁻¹*k) from continuous_const.mul continuous_id').tendsto j
    filter_upwards [tc.eventually (P.smooth (P.sub hb))] with k hk
    ext x
    have hk' : op (j⁻¹*k) • op j • x ∈ b ↔ op j • x ∈ b := Set.ext_iff.mp hk _
    simpa [mul_smul, f] using hk'
  obtain ⟨t, ht, ht'⟩ := hU.elim_nhds_subcover _ (fun j _ => hs j)
  have eq : flood U b = ⋃ j ∈ t, f j := by
    ext x
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨k,hk,hx⟩
      obtain ⟨j,hj,h : f k = f j⟩ := mem_iUnion₂.mp (ht' hk)
      exact ⟨j,hj,h ▸ show x ∈ f k from hx⟩
    · rintro ⟨j,hj,h⟩
      exact ⟨j,ht j hj,h⟩
  rw [eq]
  exact P.ring.biUnion_mem _ (fun _ _ => P.trans_small hb _)

lemma Coin.pay (h : Patrol U O) (hU : IsCO U) (hVU : V ≤ U)
    (hb : P.Coin V O b) : P.Coin U O (flood U b) :=
  ⟨flood_small hU.isCompact hb.small, fixed_flood _ _, h.indep_flood hVU hb.indep⟩

/-- Choose a finer-level representative plaque by greedy coloring. -/
lemma Coin.exists_child (hU : IsCO U) (hVU : V ≤ U)
    (col : P.Colorable V (U \ V)) (hb : P.Coin U O b) :
    ∃ c, P.Coin V O c ∧ flood U c = b := by
  obtain ⟨n,s,hs,_,cover⟩ := col
  suffices ∀ t : Finset (Fin n), ∃ c, P.Coin V O c ∧ c ⊆ b ∧
      ∀ i ∈ t, b ∩ s i ⊆ flood U c by
    obtain ⟨c,hc,sub,cov⟩ := this Finset.univ
    refine ⟨c,hc,(hb.fixed.flood_sub sub).antisymm ?_⟩
    rintro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, s i by rw [cover]; trivial)
    exact cov i (Finset.mem_univ _) ⟨hx,hi⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨_,coin_empty ..,empty_subset _,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨c,hc,sub,cov⟩ := ih
    let z := (b ∩ s i) \ flood U c
    have sub' : c ∪ z ⊆ b := union_subset sub (fun _ hx => hx.1.1)
    refine ⟨_,⟨?_,?_,?_⟩,sub',?_⟩
    · exact P.ring.union_mem hc.small (P.ring.sdiff_mem
        (P.mono (P.alg.inter_mem (P.sub hb.small) (hs i).1) hb.small inter_subset_left)
        (flood_small hU.isCompact hc.small))
    · intro j hj
      rw [preimage_union, hc.fixed j hj]
      unfold z
      rw [preimage_sdiff, preimage_inter, hb.fixed j (hVU hj), (hs i).2.1 j hj,
        fixed_flood U c j (hVU hj)]
    · intro j hj
      by_cases hu : j ∈ U
      · rw [disjoint_left]
        rintro x (xc|xz) (yc|yz)
        · exact disjoint_left.mp (hc.indep j hj) xc yc
        · exact yz.2 (((fixed_flood U c).memFD hu x).mpr (subset_flood _ _ xc))
        · exact xz.2 ⟨j,hu,yc⟩
        · exact disjoint_left.mp ((hs i).2.2 j ⟨hu,hj.2⟩) xz.1.2 yz.1.2
      · exact (hb.indep j ⟨hj.1,hu⟩).mono sub' (preimage_mono sub')
    · intro l hl x hx
      by_cases h : x ∈ flood U c
      · obtain ⟨j,hj,y⟩ := h
        exact ⟨j,hj,Or.inl y⟩
      · rcases Finset.mem_insert.mp hl with rfl|hl
        · exact subset_flood _ _ (.inr ⟨hx,h⟩)
        · exact (h (cov l hl hx)).elim

end OAI.NumberTheory.Langlands.Plaques
