module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna

/-! Producing dresses for any sufficiently large rational width. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Dress

open Supply Terrain Finset _root_.Filter

variable {I : Type} {U : UFrame I} {z : I → Badge → ℕ} {A : Badges} {a : Badge}

/-- Also records how we got here from the original station. -/
structure Sewn (D : Dress) (U : UFrame I) (z : I → Badge → ℕ) (A : Badges) : Prop where
  sub : A ⊆ D.keep
  anchor : D.a ∈ A
  sky : D.Sky U z D.keep D.a
  equal (i) : z i D.wide = z i D.a

lemma ready {f : Face} (r : Rocket U z a A) (sub : A.face ⊆ f) :
    ∀ᶠ W : ℚ in atTop, ∀ n, 2 ≤ n →
      ∃ D : Dress, D.Sewn U z A ∧ D.f = f ∧ D.W = W ∧ D.n = n := by
  filter_upwards [eventually_gt_atTop 0,
    eventually_all.mpr (fun c : f => eventually_gt_atTop (A.width c))]
    with W pos big n hn
  obtain ⟨b,fresh,k,eq,width⟩ := r.grow a.col pos
  have mem : b.col ∈ f := eq ▸ sub (mem_image_of_mem _ r.fast.1)
  have sub' : (insert b A).face ⊆ f := by
    rw [Badges.face,image_insert]
    exact insert_subset mem sub
  have room c (hc : c ∈ f) :
      (insert b A).width c < n*W := by
    rw [Badges.width, sum_insert fresh]
    have : b.width c ≤ W := by unfold Badge.width; split; exact width.le; exact pos.le
    exact (add_lt_add_of_le_of_lt this (big ⟨c,hc⟩)).trans_le
      ((two_mul W).symm.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) pos.le))
  obtain ⟨L,s,e,h,g⟩ := Livery.build k sub' pos room
  have keep := s.sub s.anchor
  refine ⟨⟨L,a,b,keep,s.sub (mem_insert_self ..),width.trans h.symm⟩,
    ⟨(subset_insert ..).trans s.sub,r.fast.1,⟨le_rfl,keep,s.rocket,s.placed⟩,
      fun _ => r.even _ _ fresh⟩,e,h,g⟩

variable {D : Dress}

abbrev clock (D : Dress) (z : I → Badge → ℕ) (i : I) : Micro :=
  zoomMicro (z i D.a)

def Sewn.rack (w : D.Sewn U z A) : Rack z D.hull :=
  ⟨_,_,D.splits,D.clock z,w.sky.uniform⟩

lemma Sewn.big (w : D.Sewn U z A) :
    Tendsto (D.clock z) U.f (comap Micro.M atTop) :=
  tendsto_comap_iff.mpr (w.sky.rocket.flight.big _ (D.keep_sub D.a_keep))

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {f : Face}

abbrev Sewn.tour (w : D.Sewn U z A) (G : Show S f D) : w.rack.Tour S f :=
  fun i => G (D.clock z i)

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Dress
