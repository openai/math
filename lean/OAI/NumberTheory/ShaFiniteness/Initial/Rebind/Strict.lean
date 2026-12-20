module
public import OAI.NumberTheory.ShaFiniteness.Initial.Rebind.Hot
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC

/-!
# Strict rebinding
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle

open Stage Stage.Obj Tower Filter Function
set_option synthInstance.maxSize 4096

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]

variable {A B : W.Bundle}

/-- Make a Face iso when cold map is an iso, and specializes onto all base lattices. -/
theorem iso_of_onto {f : A.obj ⟶ₒ B.obj}
    (hf : Bijective f)
    (hl : ∀ v, ∃ g, A.Spec B f v g ∧ ∀ y ∈ B.base v, ∃ x ∈ A.base v, g x = y) :
    ∃ i : A.face.Iso B.face, i.cold.hom = f ∧ ∀ v, A.Sync B f v (i.hot v).hom := by
  choose g hs ho using hl
  have hot (v) : ∃ e : _ ≅ₜ _, e.hom = g v :=
    Tower.Hom.iso_of_onto (hs v).sends (ho v)
      (by rw [A.rank_loc, B.rank_loc]; exact Obj.Hom.vol_eq hf)
  choose e he using hot
  let i : _ ≅ₒ _ := ⟨f,hf⟩
  refine ⟨⟨i,e,?_,?_⟩, rfl, fun v => he v ▸ (hs v).sync⟩
  · intro v X x
    have s : A.Sync B f v (e v).hom := he v ▸ (hs v).sync
    constructor
    · have t : B.Sync A i.symm.hom v (e v).inv :=
        s.inverse i.symm_apply_apply (e v).left (e v).right
      have m : i.symm.hom.map (i.hom.map X) ≤ X := by
        rw [i.symm.hom.gc]
        rintro _ ⟨y,hy,rfl⟩
        change i.symm (i y) ∈ X
        rwa [Obj.Iso.symm_apply_apply]
      intro hx
      exact (e v).left x ▸ t.carries m hx
    · exact fun hx => s.carries le_rfl hx
  · intro v x
    constructor
    · intro hx
      obtain ⟨y,hy,ey⟩ := ho v _ hx
      rw [← he] at ey
      have : y = x := (e v).toEquiv.injective ey
      exact this ▸ hy
    · rw [he]
      exact fun hx => (hs v).sends hx

/-- Factorization as quotient followed by a Face iso. -/
theorem quot_iso_of_onto {f : A.obj ⟶ₒ B.obj}
    (hf : Surjective f)
    (hl : ∀ v, ∃ g, A.Spec B f v g ∧ ∀ y ∈ B.base v, ∃ x ∈ A.base v, g x = y)
    (h : A.Good f.ker) :
    ∃ i : (A.quot f.ker h).face.Iso B.face, i.cold.hom.comp f.ker.proj = f ∧
      ∀ v, (A.quot f.ker h).Sync B i.cold.hom v (i.hot v).hom := by
  let d := f.descend f.ker le_rfl
  have dd (x) : d (f.ker.proj x) = f x := f.descend_proj _ _ _
  have cf : d.comp f.ker.proj = f := Obj.Hom.ext dd
  have db : Bijective d := by
    constructor
    · intro y z e
      obtain ⟨y,rfl⟩ := f.ker.proj_surjective y
      obtain ⟨z,rfl⟩ := f.ker.proj_surjective z
      rwa [Cut.proj_eq_proj, Obj.Hom.mem_ker, map_sub, sub_eq_zero, ← dd, ← dd]
    · intro y
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨_,dd x⟩
  obtain ⟨i,hi,hs⟩ := iso_of_onto (A := A.quot f.ker h) (B := B) db (by
    intro v
    obtain ⟨g,s,ho⟩ := hl v
    have kg : ∀ x ∈ A.red v f.ker, g x = 0 := by
      have m : f.map f.ker ≤ ⊥ := (f.gc _ _).mpr le_rfl
      intro x hx
      simpa using s.carries m hx
    let j := g.descend _ kg
    have jj (x) : j ((A.red v f.ker).proj x) = g x := g.descend_proj _ _ _
    refine ⟨j,⟨?_,?_⟩,?_⟩
    · apply (A.spec_proj _ h v).sync.of_comp_surjective (A.red v f.ker).proj_surjective
      rw [cf,Tower.Hom.ext (f := j.comp _) jj]
      exact s.sync
    · intro _ h0
      obtain ⟨x,hx,rfl⟩ := (A.red v f.ker).mem_quotLat.mp h0
      rw [jj]
      exact s.sends hx
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := ho y hy
      exact ⟨_,(A.spec_proj _ h v).sends hx,jj _⟩)
  exact ⟨i, by rwa [hi], by rwa [hi]⟩

/-- After recoating the same target face, identity agrees locally everywhere, the
    given family of columns (or single map here) is made integral, and fees of maps
    out can be measured by precomposing with it, provided one respects specializations. -/
structure Rebind (A B : W.Bundle) (f : A.obj ⟶ₒ B.obj) (c : W.Coat B.face) : Prop where
  sync (v) : c.bundle.Sync B B.obj.id v (B.loc v).id
  integral : A.Integral c.bundle f
  test {X : W.Bundle} {g : B.obj ⟶ₒ X.obj} {k}
    (hs : ∀ v, ∃ l, c.bundle.Spec X g v l)
    (hf : A.Fee X (g.comp f) k) : c.bundle.Fee X g k

theorem rebind_of_onto {f : A.obj ⟶ₒ B.obj}
    (hf : Surjective f)
    (hl : ∀ v, ∃ g, A.Spec B f v g ∧ ∀ y ∈ B.base v, ∃ x ∈ A.base v, g x = y)
    (hr : A.Rational B f) :
    ∃ c, Rebind A B f c := by
  obtain ⟨i,hf',hs⟩ := quot_iso_of_onto hf hl hr.ker
  obtain ⟨c,e⟩ := WC.Sound.transport_ex _ i
  refine ⟨c,?_,?_,?_⟩
  · intro v
    apply (e.spec v).sync.of_comp_surjective
      (show RightInverse (i.hot v).inv _ from (i.hot v).right).surjective
    exact hs v
  · rw [← hf']
    exact e.integral.comp (A.integral_proj _ _)
  · intro X g k _ hg
    have t : (A.quot _ hr.ker).Fee X (g.comp i.cold.hom) k := by
      apply (fee_proj_iff _).mpr
      rw [← hf'] at hg
      exact hg
    have eg : (g.comp i.cold.hom).comp i.cold.symm.hom = g :=
      Obj.Hom.ext fun x => congrArg g (i.cold.apply_symm_apply x)
    exact eg ▸ t.comp_integral e.inv

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
