module

public import OAI.NumberTheory.Transcendence.Geo.QC.Free
public import OAI.NumberTheory.Transcendence.Geo.ModSh.TopMap
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Sub
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Generators and presentations are categorical

For comparison with Mathlib. We show that the concrete notions on an
open set (generators, presentations) admit categorical interpretations
on the subspace. Category instances are scoped.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC.Bridge

open CategoryTheory Limits

section Abstract
variable {C : Type*} [Category* C]

/-- A quotient. -/
def QuotientOf (M A : C) : Prop := ∃ f : A ⟶ M, Epi f

/-- A presentation by two objects (generators, relations). -/
def PresentedBy [HasZeroMorphisms C] (M A B : C) : Prop :=
  ∃ f : B ⟶ A, ∃ g : A ⟶ M, ∃ h : f ≫ g = 0,
    Nonempty (IsColimit (CokernelCofork.ofπ _ h))

variable {D : Type*} [Category* D]

variable {M A B : C} {M' A' B' : D}

def inverseOn (e : C ≌ D) {x : C} {y : D} (a : e.functor.obj x ≅ y) :
    e.inverse.obj y ≅ x :=
  e.inverse.mapIso a.symm ≪≫ (e.unitIso.app x).symm

lemma QuotientOf.map (h : QuotientOf M A) (e : C ≌ D)
    (m : e.functor.obj M ≅ M') (a : e.functor.obj A ≅ A') :
    QuotientOf M' A' := by
  obtain ⟨g,_⟩ := h
  exact ⟨a.inv ≫ e.functor.map g ≫ m.hom, inferInstance⟩

lemma quotientOf_iff (e : C ≌ D)
    (m : e.functor.obj M ≅ M') (a : e.functor.obj A ≅ A') :
    QuotientOf M A ↔ QuotientOf M' A' :=
  ⟨fun h => h.map e m a, fun h => h.map e.symm (inverseOn e m) (inverseOn e a)⟩

variable [HasZeroMorphisms C] [HasZeroMorphisms D]

lemma PresentedBy.ofIso (h : PresentedBy M A B) {M' A' B' : C}
    (m : M ≅ M') (a : A ≅ A') (b : B ≅ B') :
    PresentedBy M' A' B' := by
  obtain ⟨f,g,w,⟨hc⟩⟩ := h
  exact ⟨b.inv ≫ f ≫ a.hom, a.inv ≫ g ≫ m.hom, by simp [reassoc_of% w],
    ⟨IsCokernel.ofIso f hc _ b a m (by simp) (a.hom_inv_id_assoc _)⟩⟩

lemma PresentedBy.map (h : PresentedBy M A B) (e : C ≌ D)
    (m : e.functor.obj M ≅ M') (a : e.functor.obj A ≅ A') (b : e.functor.obj B ≅ B') :
    PresentedBy M' A' B' := by
  obtain ⟨f,g,w,⟨hc⟩⟩ := h
  refine ofIso ?_ m a b
  exact ⟨_,_,_,⟨isColimitCoforkMapOfIsColimit' e.functor w hc⟩⟩

lemma presentedBy_iff (e : C ≌ D)
    (m : e.functor.obj M ≅ M') (a : e.functor.obj A ≅ A') (b : e.functor.obj B ≅ B') :
    PresentedBy M A B ↔ PresentedBy M' A' B' :=
  ⟨fun h => h.map e m a b,
    fun h => h.map e.symm (inverseOn e m) (inverseOn e a) (inverseOn e b)⟩

end Abstract

open ModSh

universe u
variable {X : Type} [TopologicalSpace X] {R : RingSh.{0,u} (TopSite X)}

scoped instance : Category (ModSh.{0,u,u} R) where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp := Hom.comp_id
  comp_id := Hom.id_comp
  assoc _ _ _ := (Hom.comp_assoc ..).symm

variable {M N P : ModSh.{0,u,u} R}

abbrev hom (f : M.Hom N) : M ⟶ N := f

lemma hom_ext {f g : M.Hom N} (e : ∀ x y, f x y = g x y) : f = g := by ext; apply e

scoped instance : HasZeroMorphisms (ModSh.{0,u,u} R) where
  zero := fun A B => show Zero (Hom A B) from inferInstance
  comp_zero := by intros; apply hom_ext; intros; rfl
  zero_comp _ _ _ f := hom_ext fun x _ => map_zero (Hom.stalk f x)

lemma epi_iff (f : M.Hom N) : Epi (hom f) ↔ ∀ x, Surjective (f x) := by
  constructor
  · intro he
    have h : (hom f) ≫ f.range.mkQ = 0 :=
      (Hom.range_le_ker_iff f f.range.mkQ).mp (by simp)
    have hz : f.range.mkQ = 0 :=
      (cancel_epi (hom f)).mp (h.trans comp_zero.symm)
    intro x y
    apply ((f x).exact_map_mkQ_range y).mp
    exact congrArg (fun f : Hom _ _ => f x y) hz
  · intro hs
    constructor
    intro P g h e
    apply hom_ext; intro x y
    obtain ⟨y,rfl⟩ := hs x y
    exact congrArg (fun f : Hom _ _ => f x y) e

lemma presentedBy_stalk_iff :
    PresentedBy P N M ↔ ∃ f : M.Hom N, ∃ g : N.Hom P,
      (∀ x, Surjective (g x)) ∧ ∀ x, Exact (f x) (g x) := by
  constructor
  · rintro ⟨f,g,w,⟨hc⟩⟩
    change M.Hom N at f
    change N.Hom P at g
    refine ⟨f,g,(epi_iff g).mp (epi_of_isColimit_cofork hc),fun x y => ⟨?_,?_⟩⟩
    · intro hy
      obtain ⟨l,hl⟩ := CokernelCofork.IsColimit.desc' hc f.range.mkQ
        ((Hom.range_le_ker_iff f f.range.mkQ).mp (by simp))
      apply ((f x).exact_map_mkQ_range y).mp
      refine (congrArg (fun h : Hom _ _ => h x y) hl.symm).trans ?_
      exact (congrArg (Hom.stalk l x) hy).trans (map_zero _)
    · exact fun h => (Hom.range_le_ker_iff f g).mpr w x h
  · rintro ⟨f,g,hs,h⟩
    have := (epi_iff g).mpr hs
    have hz : f.range ≤ g.ker := fun x _ => (h x _).mpr
    refine ⟨f,g,(Hom.range_le_ker_iff f g).mp hz,
      ⟨CokernelCofork.IsColimit.ofπ' _ _ fun k hk => ?_⟩⟩
    let e := ModSh.Equiv.ofBijective (f.range.liftQ g hz) fun x =>
      ⟨LinearMap.injective_range_liftQ_of_exact (h x), LinearMap.surjective_range_liftQ _ (hs x)⟩
    let l := f.range.liftQ k ((Hom.range_le_ker_iff f k).mpr hk)
    exact ⟨l.comp e.symm.toHom, hom_ext fun x y =>
      congrArg (l x) ((e x).symm_apply_apply (f.range.mkQ x y))⟩

variable {I J : Type u} {U : Set X}

lemma genOn_quotient_iff (hU : IsOpen U) :
    M.GenOn U I ↔ QuotientOf (M.onSet U) ((R.free I).onSet U) := by
  constructor
  · rintro ⟨g,hg,s⟩
    exact ⟨hg.onSet, (epi_iff _).mpr fun x => s _ x.2⟩
  · rintro ⟨g,h⟩
    obtain ⟨f,hf,e⟩ := Hom.exists_extend g hU
    refine ⟨f,hf,fun x hx y => ?_⟩
    obtain ⟨a,t⟩ := (epi_iff g).mp h ⟨x,hx⟩ y
    exact ⟨a,(e ⟨x,hx⟩ a).trans t⟩

lemma presOn_presentedBy_iff (hU : IsOpen U) :
    M.PresOn U I J ↔ PresentedBy (M.onSet U) ((R.free I).onSet U) ((R.free J).onSet U) := by
  rw [presentedBy_stalk_iff]
  constructor
  · rintro ⟨g,f,hg,hf,s,e⟩
    exact ⟨hf.onSet,hg.onSet,fun x => s _ x.2, fun x => e _ x.2⟩
  · rintro ⟨f,g,s,e⟩
    obtain ⟨g',hg,eg⟩ := g.exists_extend hU
    obtain ⟨f',hf,ef⟩ := f.exists_extend hU
    refine ⟨g',f',hg,hf,fun x hx => (funext (eg ⟨x,hx⟩)).symm ▸ (s ⟨x,hx⟩),fun x hx => ?_⟩
    exact (funext (eg ⟨x,hx⟩)).symm ▸ (funext (ef ⟨x,hx⟩)).symm ▸ e ⟨x,hx⟩

/-! ## The restricted free module represents a coproduct -/

variable (R U)

def incl (i : I) : (R.onSet U).self.Hom ((R.free I).onSet U) :=
  HomRegOn.onSet (show R.self.HomRegOn (R.free I) U (fun _ => Finsupp.lsingle i) from
    fun _ _ _ h => RingSh.free_regAt_single h i)

lemma exists_desc (L : ModSh.{0,u,u} (R.onSet U))
    (j : I → (R.onSet U).self.Hom L) :
    ∃! m : ((R.free I).onSet U).Hom L, ∀ i, m.comp (incl R U i) = j i := by
  let S := R.onSet U
  let F := (R.free I).onSet U
  let f (x : U) : F x →ₗ[S x] L x :=
    Finsupp.linearCombination (S x) (fun i => j i x 1)
  have e (x : U) (i : I) (r : S x) : f x (incl R U i x r) = j i x r :=
    (Finsupp.linearCombination_single _ _ _).trans
      (((j i x).map_smul r 1).symm.trans (congrArg _ (mul_one _)))
  have hf : F.HomRegOn L Set.univ f :=
    homRegOn_of_span (s := fun i x => incl R U i x 1)
      (fun i => (incl R U i).regOn (S.regOn_one _)) (fun _ _ => span_generators)
      (fun i => (funext (fun x => e x i 1)).symm ▸ (j i).regOn (S.regOn_one _))
  refine ⟨hf.hom, fun i => hom_ext (fun x => e x i), fun g hg => hom_ext fun x => ?_⟩
  exact DFunLike.congr_fun <| show g x = f x from free_ext fun i =>
    (congrArg (fun k : S.self.Hom L => k x 1) (hg i)).trans (e x i 1).symm

def isColimitFree (I : Type u) : IsColimit (Cofan.mk (f := fun _ : I => (R.onSet U).self)
    ((R.free I).onSet U) (fun i => incl R U i)) :=
  Cofan.IsColimit.mk _
    (fun t => (exists_desc R U t.pt t.inj).choose)
    (fun t => (exists_desc R U t.pt t.inj).choose_spec.1)
    (fun t => (exists_desc R U t.pt t.inj).choose_spec.2)

end QC.Bridge
end OAI.NumberTheory.Transcendence
