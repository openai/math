module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PortProfile

/-!
# The ports admitting a given profile are downward directed (unless profile zero)
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Set

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
variable {f : Profile G} {L : ℝ}

private theorem fitTest (B : Box L) :
    f ≤ B.profile ↔ ∀ z, 0 < f z →
      B.band.lo < z.1.toAdd ∧ z.1.toAdd ≤ B.band.hi ∧ f z ≤ B.age := by
  have e {z : TimeGroup G} (l : B.band.lo < z.1.toAdd) (u : z.1.toAdd ≤ B.band.hi) :
      B.profile z = B.age :=
    (Profile.bar_mem MeasurableSet.univ _ ⟨⟨l,u⟩,trivial⟩).trans (max_eq_left B.pos.le)
  constructor
  · intro h z hz
    have : z ∈ TimeGroup.rect B.band.lo B.band.hi univ := by
      by_contra n
      have a : B.profile z = 0 := Profile.bar_notMem MeasurableSet.univ _ n
      exact (hz.trans_le (h z)).ne' a
    obtain ⟨⟨l,u⟩,_⟩ := this
    exact ⟨l,u,(h z).trans_eq (e l u)⟩
  · intro h z
    rcases le_or_gt (f z) 0 with n|p
    · exact n.trans (B.profile.nonneg_apply z)
    obtain ⟨l,u,b⟩ := h z p
    exact b.trans_eq (e l u).symm

theorem commonBox {A B : Box L} (hn : f ≠ 0) (ha : f ≤ A.profile) (hb : f ≤ B.profile) :
    ∃ C, f ≤ Box.profile C ∧ C ≤ A ∧ C ≤ B := by
  obtain ⟨z,hz⟩ : ∃ z, 0 < f z := by
    by_contra! n
    exact hn (le_antisymm n (fun x => f.nonneg_apply x))
  rw [fitTest] at ha hb
  let C : Box L :=
    ⟨⟨max A.band.lo B.band.lo, min A.band.hi B.band.hi,
      ((max_lt (ha z hz).1 (hb z hz).1).trans_le
        (le_min (ha z hz).2.1 (hb z hz).2.1)),
      (sub_le_sub (min_le_left ..) (le_max_left ..)).trans A.band.short⟩,
     min A.age B.age, lt_min A.pos B.pos⟩
  refine ⟨C,(fitTest C).mpr ?_,⟨⟨le_max_left ..,min_le_left ..⟩,min_le_left ..⟩,
    ⟨⟨le_max_right ..,min_le_right ..⟩,min_le_right ..⟩⟩
  intro t p
  exact ⟨max_lt (ha t p).1 (hb t p).1, le_min (ha t p).2.1 (hb t p).2.1,
    le_min (ha t p).2.2 (hb t p).2.2⟩

theorem commonPort [Group G] [IsTopologicalGroup G] [BorelSpace G] {w : ℝ}
    {I J : Port L} (hn : f ≠ 0) (hi : I.Broad w f) (hj : J.Broad w f) :
    ∃ K : Port L, K.Broad w f ∧ K ≤ I ∧ K ≤ J := by
  cases I
  · exact ⟨_,hj,Port.le_tape _,le_rfl⟩
  cases J
  · exact ⟨_,hi,le_rfl,Port.le_tape _⟩
  obtain ⟨C,h,a,b⟩ := commonBox hn hi hj
  exact ⟨.slot C,h,a,b⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
