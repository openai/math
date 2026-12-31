module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.Fuel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.Uniform
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SpaceGlue

/-!
# Trust on bright tests is local approval by sparks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst

open CategoryTheory Sites LoomBundle

variable {k l : Type} [Field k] [Field l] {D : Display k} {E : Display l}


open Forms PrimeSpectrum

variable [IsPrest D] (M : Markings D) {X : D.Test} {R : CommAlgCat.{0} k}

private theorem narrow {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (x : PrimeSpectrum R) {a} (hx : x ∈ basicOpen a)
    (f : C(PrimeSpectrum (away R a),I)) :
    ∃ (b : R) (g : away R a ⟶ away R b) (i : I), x ∈ basicOpen b ∧
      toAway R a ≫ g = toAway R b ∧ ∀ z, f (spaceMap g.op z) = i := by
  have p := principal_toAway R a
  let m := spaceMap (toAway R a).op
  have inj : Function.Injective m :=
    localization_comap_injective (Localization.Away a) (.powers a)
  obtain ⟨y,rfl⟩ : x ∈ Set.range m := p.space_range.symm ▸ hx
  obtain ⟨_,⟨b,rfl⟩,hy,sub⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (Set.mem_image_of_mem m (show y ∈ f ⁻¹' {f y} from rfl))
    (p.space_open _ (f.continuous.isOpen_preimage _ (isOpen_discrete _)))
  have incl : basicOpen b ≤ basicOpen a := fun _ h =>
    p.space_range.subset (Set.image_subset_range _ _ (sub h))
  have j := (principal_toAway R b).hits
  obtain ⟨g,e⟩ := p.exists_lift (toAway R b)
    ((hits_basic_iff ..).mp (fun _ h => incl (j h)))
  refine ⟨b,g,f y,hy,e,fun z => ?_⟩
  obtain ⟨t,h,k⟩ := sub (j (by trivial : z ∈ _))
  rwa [← show t = spaceMap g.op z from inj (k.trans (by
    rw [← e,op_comp,spaceMap_comp]; rfl))]

theorem flashes_iff (b : Bright X) (f : X.base.unop ⟶ R) (c : Component R) :
    Flashes M X f c ↔ ∀ x : PrimeSpectrum R, ∃ a, x ∈ basicOpen a ∧
      ∃ d ∈ sparks M X, c.map (toAway R a) = d.map (f ≫ toAway R a) := by
  constructor
  · intro h x
    obtain ⟨a,hx,m⟩ := h x
    obtain ⟨Y,w,-,ew⟩ := IsPrest.hasLift X (f ≫ toAway R a).op
    obtain ⟨W,s,r,t,l⟩ := m _ (toAway_unit R a) Y w ew
    obtain ⟨I,top,dis,⟨p⟩⟩ := b.order s
    obtain ⟨t,rfl⟩ := (p.run w).surjective t
    obtain ⟨a',g,i,hx,e,k⟩ := narrow x hx t
    let u : (bare D I).obj X := ContinuousMap.const _ i
    let v := p.run (𝟙 X) u
    obtain ⟨Z,j,-,ej⟩ := IsPrest.hasLift (Display.Test.mk _ Y) g.op
    have z : W.res j (p.run w t) = W.res (j ≫ w) v := by
      rw [p.natural, p.natural _ _ u, Category.comp_id]
      refine congrArg _ (ContinuousMap.ext fun x => ?_)
      let q : C(_,I) := t
      change q (locMap j x) = i
      rw [locMap,ej]
      exact k _
    refine ⟨a',hx,r.val X v,⟨W,s,r,v,rfl⟩,?_⟩
    have same := (r.res j (p.run w t)).trans ((congrArg _ z).trans (r.res _ v).symm)
    rw [l,baseMap_comp,ew,ej] at same
    rw [←e, Component.map_comp, ← Category.assoc]
    exact same
  · intro h x
    obtain ⟨a,hx,d,s,l⟩ := h x
    refine ⟨a,hx,fun g hg => ?_⟩
    obtain ⟨t,rfl⟩ := (principal_toAway R a).exists_lift g hg
    rw [Component.map_comp,l,←Component.map_comp,Category.assoc]
    exact sparks_kindles s

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst
