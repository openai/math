module

public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Tower
public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Mixed
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Projective
import OAI.NumberTheory.Langlands.AG.Spectral

/-!
# Etaleness via infinitesimal lifts

Square-zero quotient tests only.
-/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j l : ℕ}
    {X Y Z : Space k}

def thick (C : CommAlgCat.{0} k) (I : Ideal C) : C ⟶ CommAlgCat.of k (C ⧸ I) :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)

def Thin (f : X ⟶ Y) : Prop :=
  ∀ {C : CommAlgCat.{0} k} {I : Ideal C}, I^2 = ⊥ →
    ∀ (y : Y C) x, f.app x = Y.map (thick C I) y →
      ∃! z, f.app z = y ∧ X.map (thick C I) z = x

namespace Thin

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma comp (h : Thin f) (i : Thin g) : Thin (f ≫ g) := by
  intro C I hI z x e
  obtain ⟨y,⟨hy,ey⟩,uy⟩ := i hI z (f.app x) e
  obtain ⟨w,⟨hw,ew⟩,uw⟩ := h hI y x ey.symm
  refine ⟨w, ⟨by rw [comp_app,hw,hy], ew⟩, fun t ht => ?_⟩
  exact uw t ⟨uy _ ⟨ht.1, by rw [← f.naturality,ht.2]⟩,ht.2⟩

lemma of_comp (h : Thin (f ≫ g)) (i : Mono g) : Thin f := by
  intro C I hI y x e
  obtain ⟨z,⟨hz,ez⟩,u⟩ := h hI (g.app y) x (by rw [comp_app,e,g.naturality])
  exact ⟨z,⟨app_injective g hz,ez⟩,fun t ht => u t ⟨congrArg g.app ht.1,ht.2⟩⟩

lemma sqzero {I : Ideal C} (hI : I^2 = ⊥) {x : C} (hx : x ∈ I) : x^2 = 0 := by
  have h := Ideal.pow_mem_pow hx 2
  rw [hI] at h
  exact h

lemma of_open (h : OpenImm f) : Thin f := by
  intro C I hI y x e
  have := h.mono
  obtain ⟨z,hz⟩ := h.exists_lift_point y (by
    intro p
    obtain ⟨q,rfl⟩ : p ∈ Set.range (primeMap (thick C I)) := by
      change p ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I))
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
        Ideal.mk_ker]
      exact fun t ht => p.isPrime.mem_of_pow_mem 2 (sqzero hI ht ▸ p.asIdeal.zero_mem)
    rw [← point_map, ← e]
    exact ⟨point x q,rfl⟩)
  exact ⟨z,⟨hz,app_injective f (by rw [f.naturality,hz,e])⟩,
    fun w hw => app_injective f (hw.1.trans hz.symm)⟩


lemma spec {φ : A ⟶ B} (h : Thin (Spec.map φ))
    (hp : φ.hom.toRingHom.FinitePresentation) :
    φ.hom.toRingHom.Etale := by
  let := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq (fun x => (φ.hom.commutes x).symm)
  change Algebra.Etale A B
  rw [Algebra.etale_iff]
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_, hp⟩
  intro D _ _ I hI
  let : Algebra k D := ((algebraMap A D).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A D := .of_algebraMap_eq (fun _ => rfl)
  let C := CommAlgCat.of k D
  let y : A ⟶ C := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A D)
  have lift (z : B →ₐ[A] (D ⧸ I)) :
      ∃! w : B →ₐ[A] D, (Ideal.Quotient.mkₐ A I).comp w = z := by
    let x := CommAlgCat.ofHom (z.restrictScalars k)
    obtain ⟨w,⟨hw,ew⟩,u⟩ := h (C := C) hI y x
      (show φ ≫ x = y ≫ thick C I by ext a; exact z.commutes a)
    change φ ≫ w = y at hw
    let t : B →ₐ[A] D := ⟨w.hom.toRingHom,fun a => CategoryTheory.congr_fun hw a⟩
    change w ≫ thick C I = x at ew
    refine ⟨t,AlgHom.ext (fun b => CategoryTheory.congr_fun ew b),?_⟩
    intro s hs
    have eq := u (CommAlgCat.ofHom (s.restrictScalars k))
      ⟨by change φ ≫ _ = y; ext a; exact s.commutes a,
       by change _ ≫ thick C I = x; ext b; exact DFunLike.congr_fun hs b⟩
    exact AlgHom.ext (fun b => CategoryTheory.congr_fun eq b)
  exact ⟨fun s t e => (lift _).unique e rfl, fun z => (lift z).exists⟩

lemma etale [IsScheme X] [IsScheme Y] (h : Thin f)
    (hp : LocallyFinitePresentation f) : Etale f := by
  refine Locally.of_chart ?_
  intro A B x y hx hy φ e
  have comm : Spec.map φ ≫ ofPoint y = ofPoint x ≫ f := by
    apply Space.hom_ext
    intro C ψ
    change Y.map (φ ≫ ψ) y = f.app (X.map ψ x)
    erw [Y.map_comp,e,f.naturality]
  refine Thin.spec ?_ (hp.chart hx hy e)
  exact of_comp (g := ofPoint y) (by rw [comm]; exact Thin.comp (of_open hx) h) hy.mono

end Thin
end OAI.NumberTheory.Langlands.LatticeModifications.Two

end
end

/-!
# Cut by a horizontal equation

Suppose f : X → Y has charts open in relative affine space;
g : X → Y has a rigidity property: at first-order lifts g is
constant (even specifies a new value without lifting X).
Then the equalizer has charts étale over affine space. This
is how we use that the differential of Frobenius is zero.
-/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j l : ℕ}
    {X Y Z : Space k}

/-- A realization of an equalizer locus. -/
structure Cut (f g : X ⟶ Y) (i : Z ⟶ X) : Prop where
  eq : i ≫ f = i ≫ g
  inj {A : CommAlgCat.{0} k} : Injective (i.app : Z A → X A)
  lift {A : CommAlgCat.{0} k} (x : X A) (e : f.app x = g.app x) : ∃ z, i.app z = x

namespace Cut

open Langlands

variable {f g : X ⟶ Y} {c : Z ⟶ X}

lemma eq_app (h : Cut f g c) (z : Z A) :
    f.app (c.app z) = g.app (c.app z) :=
  congrArg (·.app z) h.eq



lemma closed (h : Cut f g c) (hy : Separated (toPt Y)) : ClosedImm c := by
  have sq : IsPullback (c ≫ f) c (diagonal (toPt Y)) (pb.lift f g rfl) := by
    refine isPullback_of_app ?_ (fun _ _ _ _ e => h.inj e) ?_
    · exact Space.hom_ext fun _ z => Subtype.ext (Prod.ext rfl (h.eq_app z))
    · intro A y x hxy
      have e : (y,y) = (f.app x,g.app x) := congrArg Subtype.val hxy
      obtain ⟨e1,e2⟩ := Prod.mk.inj e
      obtain ⟨z,rfl⟩ := h.lift x (e1.symm.trans e2)
      exact ⟨z,e1.symm,rfl⟩
  exact hy.diagonal.base sq

lemma base (h : Cut f g c) {W : Space k} (j : W ⟶ X) :
    Cut (j ≫ f) (j ≫ g) (pb.snd c j) where
  eq := Space.hom_ext fun _ z => show f.app (j.app z.1.2) = g.app (j.app z.1.2) by
    rw [← z.2]; exact h.eq_app _
  inj {_} a b e := Subtype.ext (Prod.ext (h.inj (a.2.trans
    ((congrArg j.app e).trans b.2.symm))) e)
  lift x e := by
    obtain ⟨z,hz⟩ := h.lift _ e
    exact ⟨⟨(z,x),hz⟩,rfl⟩

def Rigid (g : X ⟶ Y) : Prop :=
  ∀ {C : CommAlgCat.{0} k} {I : Ideal C}, I^2 = ⊥ → ∀ x,
    ∃ y, Y.map (thick C I) y = g.app x ∧
      ∀ z, X.map (thick C I) z = x → g.app z = y

lemma rigid_pre {W : Space k} (hg : Rigid g) (j : W ⟶ X) :
    Rigid (j ≫ g) := by
  intro C I h x
  obtain ⟨y,hy,u⟩ := hg h (j.app x)
  exact ⟨y,hy,fun z hz => u _ (by rw [← j.naturality,hz])⟩

lemma thin {ι : Type} {a : X ⟶ AffSpace Y ι} (ha : OpenImm a)
    (h : Cut (a ≫ AffSpace.π Y ι) g c) (hg : Rigid g) :
    Thin (c ≫ a ≫ AffSpace.map (toPt Y) ι) := by
  intro C I hI u z ez
  obtain ⟨y,hy,uy⟩ := hg hI (c.app z)
  obtain ⟨x,⟨hx,ex⟩,ux⟩ := (Thin.of_open ha) hI (y,u.2) (c.app z)
    (Prod.ext ((h.eq_app z).trans hy.symm) (by have s := congrArg Prod.snd ez; exact s))
  obtain ⟨w,rfl⟩ := h.lift x (show (a.app x).1 = _ by rw [hx,uy x ex])
  refine ⟨w,⟨Prod.ext rfl (by have s := congrArg Prod.snd hx; exact s),h.inj (by rw [c.naturality,ex])⟩,?_⟩
  rintro v ⟨hv,ev⟩
  have ev' : X.map (thick C I) (c.app v) = c.app z := by rw [← c.naturality,ev]
  exact h.inj (ux _ ⟨Prod.ext ((h.eq_app v).trans (uy _ ev')) (by have s := congrArg Prod.snd hv; exact s),ev'⟩)


lemma lfp [IsScheme Z] (ht : LocallyFiniteType (toPt Z)) :
    LocallyFinitePresentation (toPt Z) := by
  let e := (ptIso k)
  have h := ht.comp ((OpenImm.of_isIso e.hom).etale.smooth.locallyFinitePresentation.locallyFiniteType)
  have s : LocallyFinitePresentation (toPt Z ≫ e.hom) :=
    Locally.of_onCharts fun _ x hx =>
      RingHom.FinitePresentation.of_finiteType.mp (h.onCharts x hx)
  exact s.comp ((OpenImm.of_isIso e.inv).etale.smooth.locallyFinitePresentation)

variable {d : ℕ} [AmpleAPI]

lemma model (ht : Tower f d) (hy : Separated (toPt Y))
    (h : Cut f g c) (hg : Rigid g) [Nonempty Z.Pt] :
    Model Z d := by
  have hp : ProjMap (toPt Z) := (h.closed hy).projMap.comp ht.projective
  have hr := hp.finiteType.locallyFiniteType
  have := hr.representable.scheme
  have atlas (p : Z.Pt) :
      ∃ (U : Space k) (j : U ⟶ Z),
        OpenImm j ∧ p ∈ Set.range (ptMap j) ∧
        Smooth (toPt U) ∧ FibersPureDim (toPt U) d := by
    obtain ⟨V,j,ι,a,hj,x,ha,e,fi,rfl⟩ := ht.cell (ptMap c p)
    let i := pb.fst c j
    have hi : OpenImm i := hj.pb_fst c
    have := hi.scheme
    let β := pb.snd c j ≫ a ≫ AffSpace.map (toPt Y) ι
    have hb : Thin β := thin ha (by rw [e]; exact h.base j) (rigid_pre hg j)

    have s := AffSpace.smooth_π (pt k) ι
    have l := s.locallyFinitePresentation.locallyFiniteType
    have := l.representable.scheme
    have b : Etale β := Thin.etale hb (.of_comp
      (hi.etale.smooth.locallyFinitePresentation.comp (lfp hr)) l)
    exact ⟨_,i,hi,(pb.isPullback c j).range_ptMap.symm ▸ x,
      b.smooth.comp s,(AffSpace.fibersPureDim_π ..).etale l.locallyFiniteExpansion b⟩
  have pure : PureDim Z d := by
    rw [← fibersPureDim_toPt_iff hr.locallyFiniteExpansion]
    refine FibersPureDim.of_etale_cover hr.locallyFiniteExpansion ?_
    intro p
    obtain ⟨U,j,hj,x,_,h⟩ := atlas p
    exact ⟨_,j,hj.etale,h,x⟩
  have := pt_quasiSober Z
  refine ⟨Locally.of_local hr.representable ?_,hp,pure,pure.dim_eq⟩
  intro p
  obtain ⟨U,j,hj,x,s,_⟩ := atlas p
  exact ⟨_,j,hj,x,s⟩


end Cut
open Cut

set_option backward.isDefEq.respectTransparency.types false in
lemma resident [Power k q] :
    Rigid (F (k := k) (n := n) (i := i) q) := by
  intro C I hI x
  let t := thick C I
  have hq := Power.one_lt k q
  have hk : I ≤ RingHom.ker (power q C) := by
    intro a ha
    change a ^ q = 0
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show 2 ≤ q from hq)
    rw [e,pow_add, Thin.sqzero hI ha,zero_mul]
  let D := CommAlgCat.of k (C ⧸ I)
  let r : D →+* C := Ideal.Quotient.lift I (power q C) hk
  refine ⟨send r x,?_,?_⟩
  · have e : t.hom.toRingHom.comp r = power q _ := by
      refine RingHom.ext ?_
      intro a; obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
      exact map_pow t.hom a q
    exact (send_comp t.hom.toRingHom r x).symm.trans
      (congrArg (fun f => send f x) e)
  · rintro z rfl
    change send (power q C) z = send r (send t.hom.toRingHom z)
    rw [← send_comp]
    exact congrArg (fun f => send f z) (RingHom.ext (fun _ => rfl))

lemma cut_model [Power k q] [AmpleAPI] [Grass.API]
    {a b : X ⟶ Plane k n i} {c : Z ⟶ X} {d}
    (ht : Tower a d) (h : Cut a (b ≫ F q) c)
    [Nonempty Z.Pt] : Model Z d :=
  h.model ht (projective_plane n i).proper.separated
    (rigid_pre resident b)

end OAI.NumberTheory.Langlands.LatticeModifications.Two

end
end

/-! # Smoothness and dimensions by the cut lemma -/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j l : ℕ}
    {X Y Z : Space k}

namespace Weave

def proj (hi : i ≤ n) (A : CommAlgCat.{0} k) :
    (Fin n → A) →ₗ[A] (Fin i → A) where
  toFun x j := x (Fin.castLE hi j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def standard (hi : i ≤ n) : Plan n i A :=
  ⟨(proj hi A).ker,h_rank.equiv ((proj hi A).quotKerEquivOfSurjective (by
    intro x
    refine ⟨fun j => if h : j.val < i then x ⟨j,h⟩ else 0, ?_⟩
    exact funext fun j => dite_eq_left j.isLt)).symm⟩

lemma antitone {hi : i ≤ n} {hj : j ≤ n} (h : j ≤ i) :
    (standard (A := A) hi).kernel ≤ (standard hj).kernel := by
  intro x hx
  change proj hj A x = 0
  exact funext fun t => congrFun (hx : proj hi A x = 0) (Fin.castLE h t)

lemma send_standard (hi : i ≤ n) (φ : A →+* B) :
    send φ (standard hi) = standard hi := by
  apply plan_eq
  apply spanMap_le.mpr
  intro x hx
  change proj hi B (ρ n φ x) = 0
  exact funext fun t =>
    (congrArg φ (congrFun (hx : proj hi A x = 0) t)).trans (map_zero φ)


variable [Power k q]

lemma fixed (hi : i ≤ n) : (F q).app (standard (A := A) hi) = standard hi :=
  send_standard hi _

private lemma mData (hi : i < n) :
    (minus k q n i).mem (standard (A := A) hi.le,standard hi) :=
  ⟨antitone (Nat.le_succ _), by rw [fixed]; exact antitone (Nat.le_succ _)⟩

private lemma pData (hi : i ≤ n) :
    (plus k q n i).mem (standard (A := A) hi,standard ((Nat.pred_le i).trans hi)) :=
  ⟨antitone (Nat.pred_le _), by rw [fixed]; exact antitone (Nat.pred_le _)⟩

private lemma existsPt (x : X (baseAlg k)) : Nonempty X.Pt := ⟨point x ⊥⟩

private lemma mPt (hi : i < n) : Nonempty (Minus k q n i).Pt :=
  existsPt ⟨_,mData hi⟩

private lemma pPt (hi : i ≤ n) : Nonempty (Plus k q n i).Pt :=
  existsPt ⟨_,pData hi⟩

private lemma gPt (hi : i < n) : Nonempty (Graph k q n i).Pt :=
  existsPt ⟨(⟨_,mData hi⟩,standard ((Nat.pred_le _).trans hi.le)),pData hi.le⟩


end Weave
open Weave

variable [Power k q] [AmpleAPI] [Grass.API]

lemma model_minus (hi : i < n) : Model (Minus k q n i) (n-1) := by
  have := mPt (k := k) (q := q) hi
  -- Pick FU, then V smaller by one, then U above V.
  let a := 𝟙 (Plane k n i)
  let pv := Nest.π bottom a (i+1)
  let v' := Nest.mid bottom a (i+1)
  let pu := Nest.π v' whole i
  let u' := Nest.mid v' whole i
  let c : Minus k q n i ⟶ Nest v' whole i := {
    app := fun x =>
      ⟨⟨(F q).app x.1.1,x.1.2,bot_le,x.2.2⟩,x.1.1,x.2.1,le_top⟩
    naturality := fun φ x =>
      NestPt.ext (NestPt.ext ((F q).naturality φ x.1.1) rfl) rfl
  }
  have h : Cut (pu ≫ pv) (u' ≫ F q) c := by
    refine ⟨rfl,?_,?_⟩
    · intro A x y e
      exact Subtype.ext (Prod.ext (congrArg NestPt.plan e)
        (congrArg NestPt.plan (congrArg NestPt.base e)))
    · rintro A ⟨⟨a,v,_,hv⟩,u,hu,_⟩ e
      change a = (F q).app u at e
      subst a
      exact ⟨⟨(u,v),hu,hv⟩,rfl⟩
  have t := Tower.id (projective_plane (k := k) n i)
  have tv := t.nest (.bot a) (Nat.le_succ i)
  have tu := tv.nest (.top v') (Nat.zero_le i)
  rw [show n-1 = 0 + (i+1-i)*(n-(i+1)) + (i-0)*(i+1-i) by
    rw [show i+1-i = 1 by omega]; omega]
  exact cut_model tu h

lemma model_plus (hp : 0 < i) (hi : i ≤ n) : Model (Plus k q n i) (n-1) := by
  have := pPt (k := k) (q := q) hi
  -- Pick FU, then S above it, then U inside S.
  let a := 𝟙 (Plane k n i)
  let ps := Nest.π a whole (i-1)
  let s' := Nest.mid a whole (i-1)
  let pu := Nest.π bottom s' i
  let u' := Nest.mid bottom s' i
  let c : Plus k q n i ⟶ Nest bottom s' i := {
    app := fun x =>
      ⟨⟨(F q).app x.1.1,x.1.2,x.2.2,le_top⟩,x.1.1,bot_le,x.2.1⟩
    naturality := fun φ x =>
      NestPt.ext (NestPt.ext ((F q).naturality φ x.1.1) rfl) rfl
  }
  have h : Cut (pu ≫ ps) (u' ≫ F q) c := by
    refine ⟨rfl,?_,?_⟩
    · intro A x y e
      exact Subtype.ext (Prod.ext (congrArg NestPt.plan e)
        (congrArg NestPt.plan (congrArg NestPt.base e)))
    · rintro A ⟨⟨a,s,hs,_⟩,u,_,hu⟩ e
      change a = (F q).app u at e
      subst a
      exact ⟨⟨(u,s),hu,hs⟩,rfl⟩
  have t := Tower.id (projective_plane (k := k) n i)
  have ts := t.nest (.top a) (Nat.zero_le (i-1))
  have tu := ts.nest (.bot s') (Nat.pred_le i)
  rw [show n-1 = 0 + (i-1-0)*(i-(i-1)) + (i-(i-1))*(n-i) by
    rw [show i-(i-1) = 1 by omega]; omega]
  exact cut_model tu h

lemma model_graph (hp : 0 < i) (hi : i < n) : Model (Graph k q n i) (n-1) := by
  have := gPt (k := k) (q := q) hi
  -- Pick FU, then V inside it, S above it, then U in between.
  let a := 𝟙 (Plane k n i)
  let pv := Nest.π bottom a (i+1)
  let ps := Nest.π pv whole (i-1)
  let s' := Nest.mid pv whole (i-1)
  let v' := ps ≫ Nest.mid bottom a (i+1)
  let pu := Nest.π v' s' i
  let u' := Nest.mid v' s' i
  let c : Graph k q n i ⟶ Nest v' s' i := {
    app := fun x =>
      ⟨⟨⟨(F q).app x.1.1.1.1,x.1.1.1.2,bot_le,x.1.1.2.2⟩,
        x.1.2,x.2.2,le_top⟩,x.1.1.1.1,x.1.1.2.1,x.2.1⟩
    naturality := fun φ x =>
      NestPt.ext (NestPt.ext (NestPt.ext ((F q).naturality φ x.1.1.1.1) rfl) rfl) rfl
  }
  have h : Cut (pu ≫ ps ≫ pv) (u' ≫ F q) c := by
    refine ⟨rfl,?_,?_⟩
    · intro A x y e
      have hu := congrArg NestPt.plan e
      have hs := congrArg NestPt.plan (congrArg NestPt.base e)
      have hv := congrArg NestPt.plan (congrArg NestPt.base (congrArg NestPt.base e))
      exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hu hv)) hs)
    · rintro A ⟨⟨⟨a,v,_,hv⟩,s,hs,_⟩,u,l,r⟩ e
      change a = (F q).app u at e
      subst a
      exact ⟨⟨(⟨(u,v),l,hv⟩,s),r,hs⟩,rfl⟩
  have t := Tower.id (projective_plane (k := k) n i)
  have tv := t.nest (.bot a) (Nat.le_succ i)
  have ts := tv.nest (.top pv) (Nat.zero_le (i-1))
  have e : Below v' s' := fun _ x => x.base.right.trans x.left
  have tu := ts.nest e (Nat.pred_le i)
  rw [show n-1 = 0 + (i+1-i)*(n-(i+1)) + (i-1-0)*(i-(i-1))
    + (i-(i-1))*(i+1-i) by
      rw [show i-(i-1) = 1 by omega, show i+1-i = 1 by omega]; omega]
  exact cut_model tu h

end OAI.NumberTheory.Langlands.LatticeModifications.Two
