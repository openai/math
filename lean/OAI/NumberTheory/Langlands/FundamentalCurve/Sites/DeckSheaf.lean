module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Weight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.RepTwist
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesSite
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Continuous

/-!
# Sheaves on a discrete quotient
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

namespace Deck

variable {G : Type} [Group G] (S : Deck D G) [IsSite D]

set_option backward.isDefEq.respectTransparency.types false in
private lemma reflect {P : S.quot.Testᵒᵖ ⥤ Type*} (h : Presieve.IsSheaf D.J (S.upstairs P)) :
    Presieve.IsSheaf S.quot.J P := by
  suffices ∀ (X : D.Test), ∀ s ∈ S.quot.J (S.incl.obj X), Presieve.IsSheafFor P s.arrows from
    fun {X} => this (S.up X)
  intro X s hs x hx
  let y : Presieve.FamilyOfElements (S.upstairs P)
      (s.functorPullback S.incl.functor).arrows := fun _ f => x (S.incl.map f)
  have hy : y.Compatible := by
    intro _ _ _ a b f g hf hg h
    exact hx (S.incl.map a) (S.incl.map b) (f₁ := S.incl.map f) (f₂ := S.incl.map g) hf hg
      (by rw [← S.incl.map_comp, h, S.incl.map_comp])
  obtain ⟨t, ht, hu⟩ := h _ (S.incl.pull_mem hs) y hy
  refine ⟨t, ?_, fun t' ht' => hu _ (fun _ f hf => ht' (S.incl.map f) hf)⟩
  suffices ∀ (Y : D.Test) (f : S.incl.obj Y ⟶ S.incl.obj X) (hf : s f),
      P.map f.op t = x f hf from fun {Y} => this (S.up Y)
  intro Y f
  generalize hz : S.tag f = z
  obtain ⟨g, rfl⟩ := S.factor z f hz
  intro hf
  have hg : s (S.incl.map g) := by simpa using s.downward_closed hf (inv (S.shift z Y))
  have ht : P.map (S.incl.map g).op t = x _ hg := ht g hg
  have := hx (S.shift z Y) (𝟙 _) hg hf (by simp)
  simpa [ht] using this

theorem isSheaf_iff {A : Type*} [Category* A] (P : S.quot.Testᵒᵖ ⥤ A) :
    Presheaf.IsSheaf S.quot.J P ↔ Presheaf.IsSheaf D.J (S.upstairs P) :=
  ⟨S.incl.isSheaf, fun h a => S.reflect (h a)⟩

theorem isSheaf_twist {R : Type*} [CommRing R] (w : G →* R)
    (P : S.quot.Testᵒᵖ ⥤ ModuleCat R) :
    Presheaf.IsSheaf S.quot.J (S.twist w P) ↔ Presheaf.IsSheaf S.quot.J P := by
  rw [S.isSheaf_iff, S.isSheaf_iff P]
  exact Presheaf.isSheaf_of_iso_iff (S.upstairsTwist w P)

end Deck

universe u

/-- Coordinate charts preserve sheaves. -/
theorem PiChart.isSheaf {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {R : Type*} [Ring R] {P Q : Cᵒᵖ ⥤ ModuleCat.{u} R} {ι : Type*}
    (c : PiChart P Q ι) (hQ : Presheaf.IsSheaf J Q) :
    Presheaf.IsSheaf J P := by
  intro A X s hs x hx
  let π (X : C) (i : ι) : P.obj (op X) ⟶ Q.obj (op X) :=
    ModuleCat.ofHom ((LinearMap.proj i).comp (c.e X).toLinearMap)
  have nat {Y Z : C} (a : A ⟶ P.obj (op Z)) (f : Y ⟶ Z) (i : ι) :
      (a ≫ P.map f.op) ≫ π Y i = (a ≫ π Z i) ≫ Q.map f.op := by
    ext t
    exact c.natural _ _ _
  have joint {Y : C} {a b : A ⟶ P.obj (op Y)} (h : ∀ i, a ≫ π Y i = b ≫ π Y i) : a = b := by
    ext t
    exact (c.e Y).injective (funext fun i => ConcreteCategory.congr_hom (h i) t)
  let y (i : ι) : s.arrows.FamilyOfElements (Q ⋙ coyoneda.obj (op A)) :=
    fun _ f hf => x f hf ≫ π _ i
  have compat (i) : (y i).Compatible := by
    intro _ _ _ g g' f f' hf hf' h
    change ((x f hf ≫ π _ i) ≫ Q.map g.op) = ((x f' hf' ≫ π _ i) ≫ Q.map g'.op)
    rw [← nat, ← nat]
    congr 1
    exact hx g g' hf hf' h
  choose t ht hu using fun i => hQ A s hs _ (compat i)
  change ι → (A ⟶ Q.obj (op X)) at t
  let a : A ⟶ P.obj (op X) :=
    ModuleCat.ofHom ((c.e X).symm.toLinearMap.comp (LinearMap.pi fun i => (t i).hom))
  have ha (i) : a ≫ π X i = t i := by
    ext v
    exact congrFun ((c.e X).apply_symm_apply (fun j => t j v)) i
  refine ⟨a, ?_, fun b hb => joint fun i => ?_⟩
  · intro Y f hf
    change a ≫ P.map f.op = _
    refine joint fun i => ?_
    rw [nat, ha]
    exact ht i f hf
  · rw [ha]
    apply hu
    intro Y f hf
    change (b ≫ π X i) ≫ Q.map f.op = x f hf ≫ π _ i
    rw [← nat]
    congr 1
    exact hb f hf

theorem Deck.isSheaf_withRep {G : Type} [Group G] (S : Deck D G) [IsSite D]
    {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V]
    (ρ : G →* Module.End R V) {ι : Type*} [Fintype ι] (b : V ≃ₗ[R] (ι → R))
    {P : S.quot.Testᵒᵖ ⥤ ModuleCat R} (hP : Presheaf.IsSheaf S.quot.J P) :
    Presheaf.IsSheaf S.quot.J (S.withRep ρ P) :=
  (S.isSheaf_iff _).mpr ((S.withRepChart ρ P b).isSheaf ((S.isSheaf_iff _).mp hP))

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
