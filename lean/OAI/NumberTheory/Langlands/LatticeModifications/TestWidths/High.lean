module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TestWidths

open PIT Supply Stereo Cuisine Tide Filter

variable {ι : Type*}

/-- Each column runs to infinity (in a fixed palette). -/
structure High (F : Face) (L : Filter ι) (x : ι → Qty) : Prop where
  supports : ∀ᶠ i in L, F.supports (x i)
  tends : ∀ c ∈ F, Tendsto (fun i => x i c) L atTop

namespace High

variable {F G : Face} {L : Filter ι} {x y : ι → Qty}

lemma affine {s : ι → ℚ} (hs : Tendsto s L atTop)
    {b d : Qty} (hb : F.supports b) (hd : F.supports d) (p : ∀ c ∈ F, 0 < d c) :
    High F L (fun i => b + s i • d) where
  supports := .of_forall fun i c h => by
    change b c + s i * d c = 0
    rw [hb c h, hd c h, mul_zero, add_zero]
  tends c hc := tendsto_atTop.2 fun q =>
    ((hs.atTop_mul_const (p c hc)).eventually (eventually_ge_atTop (q - b c))).mono
      fun _ h => sub_le_iff_le_add'.mp h

lemma exceeds (h : High F L x) (q : Qty) :
    ∀ᶠ i in L, ∀ c ∈ F, q c < x i c :=
  (Finset.eventually_all _).2 fun c hc => (h.tends c hc).eventually (eventually_gt_atTop _)

lemma eventually_lt (h : High F L x) (ne : F.Nonempty) {q : Qty} (hq : F.supports q) :
    ∀ᶠ i in L, q < x i := by
  filter_upwards [h.supports, h.exceeds q] with i hs hi
  obtain ⟨c, hc⟩ := ne
  refine lt_of_le_not_ge ?_ fun he => (hi c hc).not_ge (he c)
  intro k
  by_cases hk : k ∈ F
  · exact (hi k hk).le
  · exact ((hq k hk).trans (hs k hk).symm).le

lemma white (h : High F L x) : ∀ᶠ i in L, F.White (x i) := by
  filter_upwards [h.supports, h.exceeds 0] with i hs hi
  refine ⟨hs, fun c => ?_, fun r hr => ?_⟩
  · by_cases hc : c ∈ F
    · exact (hi c hc).le
    · exact (hs c hc).symm.le
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨_, hi c hc⟩

lemma add (h : High F L x) (g : High G L y) :
    High (F ∪ G) L (fun i => x i + y i) where
  supports := by
    filter_upwards [h.supports, g.supports] with i hi gi c hc
    rw [Pi.add_apply, hi c (mt (Finset.mem_union_left _) hc),
      gi c (mt (Finset.mem_union_right _) hc), add_zero]
  tends c hc := by
    rcases Finset.mem_union.mp hc with h'|g'
    · exact tendsto_atTop_mono' _
        (g.white.mono fun _ w => le_add_of_nonneg_right (w.nonneg _)) (h.tends _ h')
    · exact tendsto_atTop_mono' _
        (h.white.mono fun _ w => le_add_of_nonneg_left (w.nonneg _)) (g.tends _ g')

lemma wide (h : High F L x) {σ : Bay F} (hc : σ.hub ∈ F) :
    ∀ᶠ i in L, σ.Wide (x i) := by
  obtain ⟨q, hq⟩ := exists_rat_gt σ.bound
  filter_upwards [h.white, h.exceeds (fun _ => q)] with i hi hq'
  exact ⟨hi, lt_trans hq (Rat.cast_lt.mpr (hq' _ hc))⟩

lemma joint {t : Twin} (h : High t.fx L x) (g : High t.fy L y)
    {σ : Strait t} (p : σ.Sound) :
    ∀ᶠ i in L, σ.left.Wide (x i) ∧ σ.right.Wide (y i) ∧ σ.Wide (x i + y i) := by
  filter_upwards [h.wide (σ := σ.left) p.left, g.wide (σ := σ.right) p.right,
    (h.add g).white] with i hi gi w
  refine ⟨hi, gi, w, lt_of_lt_of_le hi.2 ?_, lt_of_lt_of_le gi.2 ?_⟩
  · exact Rat.cast_le.mpr (le_add_of_nonneg_right (gi.1.nonneg _))
  · exact Rat.cast_le.mpr (le_add_of_nonneg_left (hi.1.nonneg _))

end High
end OAI.NumberTheory.Langlands.LatticeModifications.TestWidths
