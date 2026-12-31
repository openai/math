module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.PullBase
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Glue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.IdealBC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.PatchReg
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.RegDense

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

noncomputable section

open PrimeSpectrum

variable {k : Type} [CommRing k]

/-- Function presheaf. -/
@[implicit_reducible] def functionsBase (k : Type) [CommRing k] : (Aff k)ᵒᵖ ⥤ Type where
  obj S := S.unop.unop
  map f := ↾(coeff f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

namespace Display

variable (D : Display k) [IsSite D]

theorem isSheaf_functions : Presheaf.IsSheaf D.J (D.pullBase (functionsBase k)) := by
  rw [isSheaf_iff_basic]
  intro X c x hx
  refine c.covering.joint.glue_coeff (fun i => (c.vflat i).flat) x ?_
  intro i j
  obtain ⟨P,p,q,_,h,sq⟩ := (c.vflat j).exists_square (c.f i)
  exact ⟨_,_,_,sq,hx i j P p q h.w⟩

theorem isSheaf_ideals : Presheaf.IsSheaf D.J (D.pullBase (idealsBase k)) := by
  rw [isSheaf_iff_basic]
  intro X c x hx
  refine c.covering.joint.glue_ideal (fun i => (c.vflat i).flat) x ?_
  intro i j
  obtain ⟨P,p,q,_,h,sq⟩ := (c.vflat j).exists_square (c.f i)
  exact ⟨_,_,_,sq,hx i j P p q h.w⟩

end Display

variable {S T : Aff k}

theorem hits_basic_iff (p : S ⟶ T) (a : T.unop) :
    ⊤ ≤ preimage p (basicOpen a) ↔ IsUnit (coeff p a) := by
  rw [preimage_basicOpen, ← Reg.isUnit_algebraMap_iff]
  let e := RingEquiv.ofBijective _ (Reg.top_bijective (R := S.unop))
  change IsUnit (e _) ↔ _
  exact ⟨fun h => by simpa using h.map e.symm, fun h => h.map e⟩

theorem IsPrincipal.hits {p : S ⟶ T} {a : T.unop} (hp : IsPrincipal p a) :
    ⊤ ≤ preimage p (basicOpen a) :=
  (hits_basic_iff ..).mpr (IsPrincipal.map_unit (f := p.unop) hp)

theorem IsPrincipal.bijective_pull {p : S ⟶ T} {a : T.unop} (hp : IsPrincipal p a)
    {W : affOpen S} (hw : W = ⊤) :
    Function.Bijective (Reg.pull p (hw.le.trans hp.hits)) := by
  subst W
  let := affAlg p
  have : IsLocalization.Away a S.unop := hp
  let e := IsLocalization.algEquiv (Submonoid.powers a) (Reg (basicOpen a)) S.unop
  have he : Reg.pull p hp.hits = (algebraMap S.unop _).comp e.toAlgHom.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro x
    change Reg.map _ _ _ = algebraMap _ _ (e (algebraMap _ _ x))
    erw [Reg.map_algebraMap, e.commutes]
    rfl
  rw [he]
  exact Reg.top_bijective.comp e.bijective

variable {D : Display k} {X Y Z : D.Test}

theorem exists_principal [IsSite D] (a : X.base.unop) :
    ∃ Y, ∃ f : Y ⟶ X, Cartesian f ∧ IsPrincipal (baseMap f) a := by
  obtain ⟨Y,f,h,e⟩ := IsSite.hasLift X _ (principal_toAway _ a).flat
  exact ⟨_,f,h, e.symm ▸ principal_toAway _ a⟩

theorem Cartesian.lift_principal {f : Y ⟶ X} (hf : Cartesian f)
    {a : X.base.unop} (hp : IsPrincipal (baseMap f) a)
    (g : Z ⟶ X) (h : ⊤ ≤ preimage (baseMap g) (basicOpen a)) :
    ∃ l, l ≫ f = g := by
  obtain ⟨p, e⟩ := IsPrincipal.exists_lift (f := (baseMap f).unop) hp (baseMap g).unop
    ((hits_basic_iff ..).mp h)
  obtain ⟨l, e', _⟩ := hf.exists_lift g p.op (congrArg Quiver.Hom.op e.symm)
  exact ⟨_,e'⟩

namespace Display.Patch
variable (U : D.Patch)

/-- Regular functions presheaf. -/
@[implicit_reducible] def reg : D.Testᵒᵖ ⥤ Type where
  obj X := U.sections X.unop
  map f := ↾(U.pull f.unop)
  map_id X := by ext x; exact U.pull_id x
  map_comp f g := by ext x; exact (U.pull_pull ..).symm

theorem top_of_image (f : Y ⟶ X) {W : affOpen X.base}
    (h : W ≤ U.on X) (hw : ⊤ ≤ preimage (baseMap f) W) : U.on Y = ⊤ :=
  top_unique (hw.trans ((preim_mono _ h).trans (U.map f).le))

theorem top_of_map (f : Y ⟶ X) (h : U.on X = ⊤) : U.on Y = ⊤ :=
  U.top_of_image f h.ge (fun _ _ => trivial)

/-- Subterminal "inside the patch." -/
def inside (X : D.Test) : Sieve X where
  arrows Y _ := U.on Y = ⊤
  downward_closed h g := U.top_of_map g h

theorem pull_of_res {W : affOpen X.base} (h : W ≤ U.on X) (f : Y ⟶ X)
    (hf : ⊤ ≤ preimage (baseMap f) W) (x : U.sections X) :
    Reg.pull (baseMap f) (le_top.trans hf) (Reg.res h x) = U.pull f x :=
  Reg.map_res ..

variable [IsSite D]

theorem ext_inside {x y : U.sections X}
    (he : ∀ (Y : D.Test) (f : Y ⟶ X), U.on Y = ⊤ → U.pull f x = U.pull f y) :
    x = y := by
  apply Reg.basic_ext
  intro a ha
  obtain ⟨Y,f,_,hp⟩ := exists_principal a
  have h := U.top_of_image f ha hp.hits
  apply (hp.bijective_pull h).injective
  rw [U.pull_of_res ha f hp.hits, U.pull_of_res ha f hp.hits]
  exact he _ _ h

section family
variable (x : Presieve.FamilyOfElements U.reg (U.inside X).arrows)

/-- A local function represents the family. -/
def Represents {W : affOpen X.base} (h : W ≤ U.on X) (z : Reg W) : Prop :=
  ∀ {Y} (f : Y ⟶ X) (hw : ⊤ ≤ preimage (baseMap f) W),
    Reg.pull (baseMap f) (le_top.trans hw) z = x f (U.top_of_image f h hw)


theorem exists_represents (hx : x.SieveCompatible)
    (a : X.base.unop) (ha : basicOpen a ≤ U.on X) : ∃ z, U.Represents x ha z := by
  obtain ⟨Y,f,hf,hp⟩ := exists_principal a
  have ht := U.top_of_image f ha hp.hits
  obtain ⟨z, hz⟩ := (hp.bijective_pull ht).surjective (x f ht)
  refine ⟨z, fun {Z} g hw => ?_⟩
  obtain ⟨l,rfl⟩ := hf.lift_principal hp g hw
  refine Eq.trans ?_ (hx f l ht).symm
  change _ = U.pull l (x f ht)
  rw [← hz]
  unfold pull Reg.pull
  erw [Reg.map_map]
  congr 2
  rw [baseMap_comp]
  rfl

omit [IsSite D] in
theorem represents_res {W W' : affOpen X.base} (h : W ≤ U.on X) {z : Reg W}
    (hz : U.Represents x h z) (h' : W' ≤ W) :
    U.Represents x (h'.trans h) (Reg.res h' z) := by
  intro Y f hw
  refine Eq.trans ?_ (hz f (hw.trans (preim_mono _ h')))
  exact Reg.map_res ..

theorem represents_unique {W : affOpen X.base} (h : W ≤ U.on X) {z z' : Reg W}
    (hz : U.Represents x h z) (hz' : U.Represents x h z') : z = z' := by
  apply Reg.basic_ext
  intro a ha
  obtain ⟨Y,f,_,hp⟩ := exists_principal a
  apply (hp.bijective_pull (U.top_of_image f (ha.trans h) hp.hits)).injective
  exact (U.represents_res x h hz ha f hp.hits).trans (U.represents_res x h hz' ha f hp.hits).symm

end family

theorem res_eq_if {W : affOpen X.base} (h : W ≤ U.on X) {x y : U.sections X}
    (he : ∀ {Y} (f : Y ⟶ X), ⊤ ≤ preimage (baseMap f) W →
      U.pull f x = U.pull f y) :
    Reg.res h x = Reg.res h y := by
  apply Reg.basic_ext
  intro a ha
  rw [Reg.res_res, Reg.res_res]
  obtain ⟨Y,f,_,hp⟩ := exists_principal a
  apply (hp.bijective_pull (U.top_of_image f (ha.trans h) hp.hits)).injective
  rw [U.pull_of_res _ f hp.hits, U.pull_of_res _ f hp.hits]
  exact he _ (hp.hits.trans (preim_mono _ ha))

theorem reg_inside (X : D.Test) : Presieve.IsSheafFor U.reg (U.inside X).arrows := by
  intro x hx
  rw [Presieve.compatible_iff_sieveCompatible] at hx
  choose z hz using (fun a : Basics (U.on X) => U.exists_represents x hx _ a.2)
  obtain ⟨s,hs,_⟩ := Reg.glue _ (fun a => a.2) (basics_cover (U.on X)) z
    (fun a b => U.represents_unique x (inf_le_left.trans a.2)
      (U.represents_res x a.2 (hz a) inf_le_left)
      (U.represents_res x b.2 (hz b) inf_le_right))
  have work (Y : D.Test) (f : Y ⟶ X) (hf : U.on Y = ⊤) : U.pull f s = x f hf := by
    let v (a : Basics (U.on X)) := preimage (baseMap f) (basicOpen a.val)
    have c : U.on Y ≤ ⨆ a, v a := by
      intro y h
      have hy : y ∈ preimage (baseMap f) (U.on X) := (U.map f).ge h
      obtain ⟨a,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp (basics_cover (U.on X) hy)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a,ha⟩
    refine Reg.cover_ext v (fun _ => le_top.trans hf.ge) c fun a =>
      U.res_eq_if _ (fun g hg => ?_)
    rw [U.pull_pull]
    have h : ⊤ ≤ preimage (baseMap (g ≫ f)) (basicOpen a.val) := by
      rw [baseMap_comp]
      exact hg
    rw [← U.pull_of_res a.2 _ h, hs a, hz a _ h]
    exact hx f g hf
  exact ⟨s, fun _ => work _, fun t ht => U.ext_inside
    (fun _ f hf => Eq.trans (ht f hf) (work _ f hf).symm)⟩

omit [IsSite D] in
theorem bijective_top (h : U.on X = ⊤) :
    Function.Bijective (algebraMap X.base.unop (U.sections X)) := by
  unfold sections
  rw [h]
  exact Reg.top_bijective

theorem reg_glues_top (h : U.on X = ⊤) {S : Sieve X} (hS : S ∈ D.J X) :
    Presieve.IsSheafFor U.reg S.arrows := by
  intro x hx
  rw [Presieve.compatible_iff_sieveCompatible] at hx
  have b {Y} (f : Y ⟶ X) := U.bijective_top (U.top_of_map f h)
  choose y hy using (fun {Y} (f : Y ⟶ X) (hf : S f) => (b f).surjective (x f hf))
  let z : Presieve.FamilyOfElements (D.pullBase (functionsBase k)) S.arrows := @y
  have hz : z.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro Y Z f g hf
    change y (g ≫ f) _ = coeff (baseMap g) (y f hf)
    apply (b (g ≫ f)).injective
    rw [hy, ← U.pull_algebraMap, hy]
    exact hx _ _ hf
  obtain ⟨s,hs,us⟩ := (isSheaf_iff_isSheaf_of_type ..).mp D.isSheaf_functions S hS z hz
  refine ⟨algebraMap X.base.unop (U.sections X) s, ?_, ?_⟩
  · intro Y f hf
    refine Eq.trans (U.pull_algebraMap f s) ?_
    have e : coeff (baseMap f) s = y f hf := hs f hf
    rw [e, hy]
  · intro t ht
    obtain ⟨t',rfl⟩ := (U.bijective_top h).surjective t
    refine congrArg _ (us t' ?_)
    intro Y f hf
    change coeff (baseMap f) t' = y f hf
    apply (b f).injective
    rw [hy, ← U.pull_algebraMap]
    exact ht _ hf

theorem isSheaf_reg : Presheaf.IsSheaf D.J U.reg := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS
  exact Presieve.isSheafFor_trans _ (U.inside X) _ (U.reg_inside _)
    (fun _ _ _ => (U.reg_inside _).isSeparatedFor)
    (fun _ f hf => U.reg_glues_top hf (D.J.pullback_stable f hS))

theorem sections_ext {x y : U.sections X}
    (h : Locally X (fun _ f => U.pull f x = U.pull f y)) : x = y :=
  Locally.eq U.isSheaf_reg h

end Display.Patch

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
