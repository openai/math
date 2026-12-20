module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Rates
public import OAI.NumberTheory.RankCircuits.Spectrum.Test
public import OAI.NumberTheory.RankCircuits.World

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum

/-- Fit positive band containing r into any open neighborhood. -/
lemma reserve_band {r : ℝ} (hr : 0 < r) {U : Set ℝ} (h : IsOpen U) (hu : r ∈ U) :
    ∃ b : Band, b.a < r ∧ r < b.b ∧ Set.Ioo b.a b.b ⊆ U := by
  obtain ⟨a,c,hac,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.mem_nhds hu)
  exact ⟨⟨max a (r/2), c, by cash, by cash [hac.1,hac.2]⟩,
    max_lt hac.1 (by cash), hac.2, fun _ ht => e ⟨(le_max_left ..).trans_lt ht.1,ht.2⟩⟩

namespace Stage

variable {K : Type} [Field K] {R : Stage K} (F : Frame R.S)
  {U : Set F.M} {x : R.A} {P : R.Port}

lemma e_slab (b : Band) (x : R.A) :
    R.p.e F (F.slab b) x = R.slab b.a b.b x := by
  let G := (hdir R.S).f
  rw [R.p.cross_eq (F.slab_tandem G b),G.slab_eq, ← R.p.inter G
    (isCell_half _ (neg_ne_zero.mpr b.pos.ne')) (isCell_half _ b.pos'.ne')]
  rfl

lemma slab_pos {S : Scene} (F : Frame S) (b : Band) : PosBand (F.slab b) := ⟨_,_,b.pos,Set.Subset.rfl⟩

variable {F}

def Port.Stable (P : R.Port) :=
  ∀ (F : Frame R.S) U, IsCell U → ∀ x, P x → P (R.p.e F U x)

lemma Port.stable_bot : (⊥ : R.Port).Stable := by
  intro _ _ _ x hx
  rw [bot_iff.mp hx,map_zero]
  exact Port.zero _

/-- A cell projection belongs if all points with rates
in a closed set containing the cell frequencies belong. -/
lemma Port.Stable.cell (st : P.Stable) (hu : IsCell U) (hp : PosBand U)
    {C : Set ℝ} (hc : IsClosed C) (hC : ∀ q ∈ U, q.fst ∈ C)
    (h : ∀ p : R.Point, p.r ∈ C → P (p.e x)) :
    P (R.p.e F U x) := by
  have on : P.On (R.p.e F U x) := by
    intro p
    change P (R.slice p.i _)
    rw [R.slice_comm _ _ _ hu x]
    by_cases hr : p.r ∈ C
    · exact st F U hu _ (h p hr)
    obtain ⟨b,l,r,e⟩ := reserve_band p.pos hc.isOpen_compl hr
    rw [← (p.loc x).slab_eq b.pos.ne' b.pos'.ne' l r, ← e_slab F,
      R.p.inter F hu (F.slab_cell b),
      show U ∩ F.slab b = ∅ from
         Set.eq_empty_iff_forall_notMem.mpr (fun q hq => e hq.2 (hC q hq.1)),
      R.p.empty]
    exact P.zero
  obtain ⟨a,c,ha,sub⟩ := hp
  let b : Band := ⟨a,max c (a+1),ha,by cash⟩

  have hle : U ⊆ F.slab b :=
    fun _ hq => ⟨(sub hq).1,(sub hq).2.trans_le (le_max_left ..)⟩
  have k := on.slab b.pos b.pos'
  rwa [← e_slab F, R.p.inter F (F.slab_cell b) hu,
    Set.inter_eq_right.mpr hle] at k

lemma Port.Stable.on_iff (st : P.Stable) :
    P.On x ↔ ∀ F U, IsCell U → PosBand U → P (R.p.e F U x) := by
  refine ⟨fun h _ _ hu hp => st.cell hu hp isClosed_univ
    (fun _ _ => Set.mem_univ _) (fun p _ => h p),fun h => on_of_slab ?_⟩
  intro a b ha hb
  let F : Frame R.S := Classical.ofNonempty
  rw [← e_slab F ⟨a,b,ha,hb⟩ x]
  exact h _ _ (F.slab_cell _) (slab_pos ..)

lemma Port.ok.of_band {b : Band} (h : P (R.p.e F (F.slab b) x))
    (p : R.Point) (l : b.a < p.r) (r : p.r < b.b) : P (p.e x) := by
  rw [e_slab] at h
  exact h.of_slab b.pos.ne' b.pos'.ne' l r p.loc

end Stage

end OAI.NumberTheory.RankCircuits.Sharp
