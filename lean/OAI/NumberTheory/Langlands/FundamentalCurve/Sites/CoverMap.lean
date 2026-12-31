module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoverInduction

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

variable {k k' : Type} [CommRing k] [CommRing k'] {D : Display k}

section functor
variable {E : Display k'} (F : D.Test ⥤ E.Test)

theorem pull_mem_of_basic [IsSite E]
    (h : ∀ (X : D.Test) (c : BasicCover (F.obj X)),
      (Sieve.ofArrows c.Y c.f).functorPullback F ∈ D.J X)
    {X : D.Test} {S : Sieve (F.obj X)} (hs : S ∈ E.J (F.obj X)) :
    S.functorPullback F ∈ D.J X := by
  suffices ∀ {Y : E.Test} (R : Sieve Y), Built R → ∀ (X : D.Test) (g : F.obj X ⟶ Y),
      (R.pullback g).functorPullback F ∈ D.J X by
    simpa using this S (.of_mem hs) X (𝟙 _)
  intro Y R hr
  induction hr with
  | leaf hr =>
    intro X g
    rw [Sieve.id_mem_iff_eq_top.mp hr]
    simp
  | node c _ ih =>
    intro X g
    refine D.J.transitive (h X (c.pull g)) _ (fun Z f hf => ?_)
    have h' : Sieve.ofArrows c.Y c.f (F.map f ≫ g) := by
      change ((Sieve.ofArrows c.Y c.f).pullback g) _
      rw [← Sieve.ofArrows_eq_pullback_of_isPullback _ (c.square g)]
      exact hf
    obtain ⟨i, a, e⟩ := Sieve.ofArrows.exists h'
    rw [← Sieve.functorPullback_pullback, ← Sieve.pullback_comp, e, Sieve.pullback_comp]
    exact ih i Z a

theorem push_mem_of_basic [IsSite D]
    (h : ∀ (X : D.Test) (c : BasicCover X), Covering (fun i => F.map (c.f i)))
    {X : D.Test} {S : Sieve X} (hs : S ∈ D.J X) :
    S.functorPushforward F ∈ E.J (F.obj X) := by
  replace hs := Built.of_mem hs
  induction hs with
  | leaf hs =>
    rw [Sieve.id_mem_iff_eq_top.mp hs, Sieve.functorPushforward_top]
    apply E.J.top_mem
  | node c _ ih =>
    exact (h _ c).trans (fun i =>
      E.J.superset_covering (Sieve.functorPushforward_pullback_le ..) (ih i))

end functor

variable {E : Display k} [IsSite D] {X : D.Test}

theorem DisplayMap.pull_mem [IsSite E] (F : DisplayMap D E) {S : Sieve (F.obj X)}
    (hs : S ∈ E.J (F.obj X)) : S.functorPullback F.functor ∈ D.J X := by
  refine pull_mem_of_basic F.functor ?_ hs
  intro X c
  let d := BasicCover.lift X c.basic
  apply d.covering.sieve
  intro i
  have hb : baseMap (F.map (d.f i)) = 𝟙 (c.Y i).base ≫ baseMap (c.f i) := by
    rw [F.base_map, Category.id_comp]
    exact BasicCover.base_lift _ _ _
  obtain ⟨l, e, _⟩ := (c.cartesian i).exists_lift _ _ hb
  change Sieve.ofArrows c.Y c.f (F.map _)
  exact (Sieve.mem_ofArrows_iff ..).mpr ⟨i, l, e.symm⟩

theorem DisplayMap.push_mem (F : DisplayMap D E) [IsSiteMap F] {S : Sieve X}
    (hs : S ∈ D.J X) : S.functorPushforward F.functor ∈ E.J (F.obj X) :=
  push_mem_of_basic F.functor (fun _ c => (c.map F).covering) hs

theorem Covering.map {ι : Type*} {U : ι → D.Test} {f : ∀ i, U i ⟶ X} (hf : Covering f)
    (F : DisplayMap D E) [IsSiteMap F] : Covering (fun i => F.map (f i)) := by
  have h := F.push_mem hf
  rw [Sieve.functorPushforward_ofArrows] at h
  exact h

def VCover.map (c : VCover X) (F : DisplayMap D E) [IsSiteMap F] :
    VCover (F.obj X) where
  ι := c.ι
  Y i := F.obj (c.Y i)
  f i := F.map (c.f i)
  vflat i := (c.vflat i).map F
  covering := c.covering.map F

theorem Locally.comap [IsSite E] (F : DisplayMap D E)
    {Q : ∀ ⦃Y⦄, (Y ⟶ F.obj X) → Prop} (h : Locally (F.obj X) Q) :
    Locally X (fun _ f => Q (F.map f)) :=
  of_sieve (F.pull_mem h) (fun _ _ hf => holds hf)

theorem Locally.map {P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop} (h : Locally X P)
    (F : DisplayMap D E) [IsSiteMap F] {Q : ∀ ⦃Y⦄, (Y ⟶ F.obj X) → Prop}
    (h' : ∀ ⦃Y⦄ (f : Y ⟶ X), P f → ∀ ⦃Z⦄ (g : Z ⟶ F.obj Y), Q (g ≫ F.map f)) :
    Locally (F.obj X) Q := by
  obtain ⟨c, hc⟩ := h.vcover
  exact (c.covering.map F).locally (fun i => h' _ (hc i))

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
