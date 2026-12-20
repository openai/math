module

public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Finiteness
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Ampleness test for curves

On a proper smooth relative curve over a Noetherian local ring
with connected special fiber, if an invertible sheaf has a section
with finite and nonempty zero set on the special fiber, then it is ample.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open Function IsLocalRing

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Proper

namespace Curve

variable {R : Type} [CommRing R] [IsLocalRing R] {X Y : Scheme.{0}}

/-! ## Finiteness criteria -/

abbrev center (R : Type) [CommRing R] [IsLocalRing R] : Sp R := closedPoint R

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

lemma closed_over (f : X ⟶ Sp R) [IsProper f]
    (x : X) (hx : IsClosed {x}) : f x = closedPoint R :=
  Set.mem_singleton_iff.mp
    ((specializes_closedPoint (R := R) (f x)).mem_closed
      (by simpa only [Set.image_singleton] using! f.isClosedMap _ hx)
      (Set.mem_singleton (f x))) |>.symm

lemma finite_closed_fibers [CompactSpace X] (f : X ⟶ Y) [IsProper f]
    (h : ∀ x : X, IsClosed {x} → (f ⁻¹' {f x}).Finite) : IsFinite f := by
  suffices LocallyQuasiFinite f from .of_isProper_of_locallyQuasiFinite f
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  by_contra hn
  have : (f.quasiFiniteLocus : Set X)ᶜ.Nonempty :=
    Set.nonempty_compl.mpr fun e => hn (SetLike.coe_injective e)
  obtain ⟨x,hx,hc⟩ := f.quasiFiniteLocus.isOpen.isClosed_compl.exists_closed_singleton this
  have := h x hc
  have : Finite (f.fiber (f x)) := (f.fiberHomeo (f x)).finite_iff.mpr ‹_›
  exact hx (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _))

lemma finite_special (f : X ⟶ Sp R) [IsProper f]
    (h : (f ⁻¹' {center R}).Finite) : IsFinite f := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  apply finite_closed_fibers
  intro x hx
  rwa [closed_over f x hx]

open TopologicalSpace in
lemma finite_dim_one {T : Type} [TopologicalSpace T] [NoetherianSpace T]
    [IrreducibleSpace T] [T0Space T]
    (hd : topologicalKrullDim T ≤ 1)
    {s : Set T} (hs : IsClosed s) (ne : s ≠ Set.univ) :
    s.Finite := by
  obtain ⟨U, hfin, hc, hi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  refine hfin.sUnion ?_
  intro u hu
  let D : IrreducibleCloseds T := ⟨u, hi u hu, hc u hu⟩
  rcases Order.krullDim_le_one_iff.mp hd D with h | h
  · obtain ⟨x,hx,hc⟩ := D.isClosed.exists_closed_singleton D.isIrreducible.1
    let Z : IrreducibleCloseds T := ⟨{x}, isIrreducible_singleton, hc⟩
    have : D ≤ Z := h (show Z ≤ D from Set.singleton_subset_iff.mpr hx)
    exact (Set.finite_singleton x).subset this
  let Z : IrreducibleCloseds T := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T,
    isClosed_univ⟩
  have hle : Z ≤ D := h (show D ≤ Z from Set.subset_univ _)
  exact (ne (Set.eq_univ_of_univ_subset (Set.Subset.trans
    (show Set.univ ⊆ u from hle) (Set.subset_sUnion_of_mem hu)))).elim

lemma finite_closed_special (f : X ⟶ Sp R) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace (f.fiber (closedPoint R))]
    {s : Set X} (hs : IsClosed s) (le : s ⊆ f ⁻¹' {center R})
    (ne : ¬ (f ⁻¹' {center R}) ⊆ s) :
    s.Finite := by
  let F := f.fiber (closedPoint R)
  let i := f.fiberι (closedPoint R)
  let K := IsLocalRing.ResidueField ((Sp R).presheaf.stalk (center R))
  let g : F ⟶ Sp K := f.fiberToSpecResidueField (closedPoint R)
  have hg : SmoothOfRelativeDimension 1 g :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f _)
      (inferInstanceAs (SmoothOfRelativeDimension 1 f))
  obtain ⟨hg,dim⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp hg
  have := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsProper g :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f _) (inferInstanceAs (IsProper f))
  have := QuasiCompact.compactSpace_of_compactSpace g
  have : AlgebraicGeometry.IsNoetherian F := ⟨⟩
  have := g.isIntegral_of_smooth
  have hd : topologicalKrullDim F ≤ 1 := by
    rw [g.dim_eq_iSup_rdim]
    simp [dim]
  rw [← f.range_fiberι] at le ne
  have : (i ⁻¹' s).Finite := finite_dim_one hd (hs.preimage i.continuous)
    (fun eq => ne (Set.range_subset_iff.mpr fun x =>
      show x ∈ i ⁻¹' s from eq.symm ▸ Set.mem_univ x))
  rw [← Set.image_preimage_eq_of_subset (f := i) le]
  exact this.image i

lemma finite_by_slice (f : X ⟶ Sp R) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace (f.fiber (closedPoint R))]
    (u : X ⟶ Y) (g : Y ⟶ Sp R) [IsSeparated g] (e : u ≫ g = f)
    (T : Set Y)
    (h : {x : X | f x = closedPoint R ∧ u x ∈ T}.Nonempty)
    (ht : {x : X | f x = closedPoint R ∧ u x ∈ T}.Finite) :
    IsFinite u := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : IsProper (u ≫ g) := e ▸ ‹IsProper f›
  have := IsProper.of_comp u g
  apply finite_closed_fibers
  intro x hx
  have over (a : X) (ha : u a = u x) : f a = closedPoint R := by
    rw [← closed_over f x hx]
    rw [← e, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ha]
  by_cases hxT : u x ∈ T
  · refine ht.subset fun a ha => ?_
    change u a = u x at ha
    exact ⟨over a ha,ha.symm ▸ hxT⟩
  obtain ⟨b,hb,hbT⟩ := h
  refine finite_closed_special f ((show IsClosed {u x} from by
    simpa only [Set.image_singleton] using u.isClosedMap _ hx).preimage u.continuous)
      (fun a => over a) ?_
  intro le
  exact hxT ((show u b = u x from le hb) ▸ hbT)
open ModSh

/-! ## Modules supported scheme-theoretically on the zero scheme -/

lemma bc_bijective {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    {φ : A →+* B} {u : M → N} (h : IsBC φ u) (hφ : Function.Surjective φ)
    (hk : RingHom.ker φ ≤ Module.annihilator A M) : Bijective u := by
  let e : A →+* Module.End A M := Module.toModuleEnd A M
  have hk' : RingHom.ker φ ≤ RingHom.ker e :=
    fun r hr => RingHom.mem_ker.mpr <| LinearMap.ext (Module.mem_annihilator.mp (hk hr))
  let v := φ.liftOfSurjective hφ ⟨e,hk'⟩
  let := Module.compHom M v
  have ev : v.comp φ = e := φ.liftOfSurjective_comp _ _
  let i : M →ₛₗ[φ] M :=
    ⟨AddMonoidHom.id M, fun r x => LinearMap.congr_fun (DFunLike.congr_fun ev.symm r) x⟩
  obtain ⟨p,hp⟩ := h.exists_lift i
  exact ⟨(show LeftInverse p u from hp).injective, h.surjective hφ⟩

variable (f : X ⟶ Sp R) [IsProper f]
  {L : X.Line} {s : X.Raw}

def centerZeros (f : X ⟶ Sp R) (s : X.Raw) : Set X :=
  {x | f x = center R ∧ ¬ IsUnit (s x)}

lemma supported (hs : L.Reg s) (fin : (centerZeros f s).Finite)
    {M : ModSh X.𝒪} (hM : M.QC) (hk : ∀ x (m : M x), s x • m = 0) :
    M.Acyclic ∧ M.Generated := by
  obtain ⟨I,hI⟩ := Scheme.IdealSheafData.exists_ideal_line hs
  let i := I.subschemeι
  have hi := IsClosedImmersion.isClosedEmbedding i
  have range (x) : x ∈ Set.range i ↔ ¬ IsUnit (s x) := by
    rw [I.range_subschemeι, SetLike.mem_coe,
      I.mem_support_iff_stalk_ne_top, hI, Ne, Ideal.span_singleton_eq_top]
  have : IsFinite (i ≫ f) := by
    apply finite_special
    apply Set.Finite.subset <| fin.preimage hi.injective.injOn
    exact fun y hy => ⟨hy, (range _).mp (Set.mem_range_self y)⟩
  have : IsAffine I.subscheme := isAffine_of_isAffineHom (i ≫ f)
  let N := i.map𝒪.pullMod M
  let u := i.map𝒪.unitMod M
  have bc : u.IsBC := i.map𝒪.isBC_unitMod M
  have surj (y) : Function.Surjective (i.map𝒪 y) :=
    SurjectiveOnStalks.stalkMap_surjective i y
  have bij (y) : Bijective (u y) := by
    refine bc_bijective (bc y) (surj y) ?_
    change RingHom.ker (i.mapOs y) ≤ _
    rw [← i.stalk_ker y, I.ker_subschemeι, hI, Ideal.span_le]
    exact Set.singleton_subset_iff.mpr (Module.mem_annihilator.mpr (hk _))
  have out (x) (hx : x ∉ Set.range i) : Subsingleton (M x) := by
    rw [range,not_not] at hx
    exact ⟨fun a b => hx.smul_left_cancel.mp (by rw [hk,hk])⟩
  have push : u.IsPush :=
    (ModSh.Map.isPush_iff_isClosedEmbedding hi).mpr ⟨bij, out⟩
  have qc : N.QC := bc.qc hM
  constructor
  · intro j hj
    have : Subsingleton (N.H j) := qc.acyclic j hj
    exact (push.bijective_H_closed hi j).injective.subsingleton
  have gen : N.Generated :=
    (qc.secModels (isAffineOpen_top _)).generatedOn
  intro x _
  by_cases h : x ∈ Set.range i
  · obtain ⟨y,rfl⟩ := h
    have : RingHomSurjective (i.map𝒪 y) := ⟨surj y⟩
    refine (Submodule.comap_map_eq_of_injective (bij y).injective _).symm.trans ?_
    rw [Submodule.map_span]
    convert (Submodule.comap_top (u y)) using 2
    apply top_unique
    rw [← gen y (Set.mem_univ _)]
    apply Submodule.span_mono
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨t,ht,htv⟩ := push.surj_raw isOpen_univ hv
    exact ⟨_,⟨t,ht,rfl⟩,htv y trivial⟩
  · have := out x h
    exact Subsingleton.elim ..

/-! ## Getting sections at zeros -/

lemma exact_piece {M N : ModSh X.𝒪} (u : M.Hom N)
    (hk : u.ker.mod.Acyclic) (hc : u.range.quotient.Acyclic) :
    Function.Surjective (u.H 1) ∧
    (Injective (u.H 1) → Function.Surjective u.range.mkQ.sections) := by
  let p := u.codRestrict u.range (fun _ a => ⟨a,rfl⟩)
  have es : ShortExact u.ker.subtype p := by
    refine ⟨fun _ => Subtype.val_injective, fun _ a => ?_, fun _ => ?_⟩
    · exact ⟨fun h => ⟨⟨a, congrArg Subtype.val h⟩, rfl⟩,
        by rintro ⟨b,rfl⟩; exact Subtype.ext b.property⟩
    · rintro ⟨_,a,rfl⟩
      exact ⟨a,rfl⟩
  have hp : Function.Surjective (p.H 1) :=
    Cx.surj_of_exact_zero (es.les.right rfl) (hk _ (by decide))
  have t := u.range.shortExact.les
  have eq : u.H 1 = _ := (u.range.subtype.comp_H p 1)
  rw [eq]
  refine ⟨(Cx.surj_of_exact_zero (t.mid _) (hc 1 (by decide))).comp hp, fun h => ?_⟩
  have inj : Injective (u.range.subtype.H 1) := by
    intro a b hab
    obtain ⟨a,rfl⟩ := hp a
    obtain ⟨b,rfl⟩ := hp b
    rw [h hab]
  intro v
  obtain ⟨w,hw⟩ := (t.right (show (0:ℤ)+1=1 from rfl) (u.range.quotient.hZero v)).mp (inj (by
    rw [map_zero]
    exact (t.left (show (0:ℤ)+1=1 from rfl) _).mpr ⟨_,rfl⟩))
  obtain ⟨w,rfl⟩ := N.hZero.surjective w
  rw [u.range.mkQ.H_hZero] at hw
  exact ⟨w,u.range.quotient.hZero.injective hw⟩

local instance (x : X) : IsLocalRing (X.𝒪 x) :=
  inferInstanceAs (IsLocalRing (X.presheaf.stalk x))

lemma unit_section {A B : X.Line} (u : A.toMod.Hom B.toMod)
    (x : X) (hx : ∀ a, u x a ∈ maximalIdeal (X.𝒪 x))
    (hc : u.range.quotient.Generated)
    (surj : Function.Surjective u.range.mkQ.sections) :
    ∃ v : X.Raw, B.Reg v ∧ IsUnit (v x) := by
  by_contra! h
  let P : Submodule (X.𝒪 x) (B.toMod x) := maximalIdeal (X.𝒪 x)
  have le : u.range x ≤ P := by
    rintro _ ⟨a,rfl⟩
    exact hx a
  have genP : ⊤ ≤ P.map (u.range.mkQ x) := by
    rw [← hc x trivial]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨w, hw⟩ := surj (Sheets.mkGlobal _ t (Sheets.global_of_regAt (fun y => ht trivial)))
    exact ⟨w x (), h _ (B.reg_sections w),
      congrArg (fun t => t x ()) hw⟩
  have : 1 ∈ maximalIdeal (X.𝒪 x) := by
    let a : B.toMod x := (1 : X.𝒪 x)
    obtain ⟨b,hb,e⟩ := genP (Submodule.mem_top (x := u.range.mkQ x a))
    have hdiff : a - b ∈ u.range x :=
      (Submodule.Quotient.mk_eq_zero _).mp (show u.range.mkQ x (a-b) = 0 by
        rw [map_sub, e, sub_self])
    exact (P.sub_mem_iff_left hb).mp (le hdiff)
  exact this isUnit_one

lemma move (hs : L.Reg s) (fin : (centerZeros f s).Finite) (n : ℕ) :
    ∃ u : (L^n).toMod.Hom (L^(n+1)).toMod,
      Function.Surjective (u.H 1) ∧
      (Injective (u.H 1) → (L^(n+1)).GloballyGenerated) := by
  rw [pow_succ']
  let A := L^n
  let B := L * A
  let u : A.toMod.Hom B.toMod := A.toMod.smulMap _ hs
  have hk := supported f hs fin (ModSh.QC.ker u A.qc B.qc)
    (fun x a => Subtype.ext a.property)
  have kill (x : X) (b : u.range.quotient x) : s x • b = 0 := by
    obtain ⟨b,rfl⟩ := u.range.mkQ_surjective x b
    rw [←map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b,rfl⟩
  have hc := supported f hs fin (ModSh.QC.coker u A.qc B.qc) kill
  obtain ⟨surj, surj'⟩ := exact_piece u hk.1 hc.1
  refine ⟨u, surj, fun inj x => ?_⟩
  by_cases hx : IsUnit (s x)
  · rw [← pow_succ']
    exact ⟨_,hs.pow _, hx.pow _⟩
  exact unit_section u x (fun a => Ideal.mul_mem_right _ (maximalIdeal (X.𝒪 x)) hx) hc.2 (surj' inj)

lemma stabilize {A : Type} [CommRing A] (H : ℕ → Type)
    [∀ n, AddCommGroup (H n)] [∀ n, Module A (H n)] [IsNoetherian A (H 0)]
    (v : ∀ n, H n →ₗ[A] H (n+1))
    (h : ∀ n, Function.Surjective (v n)) :
    ∃ n, Injective (v n) := by
  obtain ⟨_, ⟨n,u,hu,rfl⟩, hmax⟩ := wellFounded_gt.has_min
    {s | ∃ (n : ℕ) (u : H 0 →ₗ[A] H n), Function.Surjective u ∧ s = LinearMap.ker u}
    ⟨_,0,.id,surjective_id,rfl⟩
  have le : LinearMap.ker u ≤ LinearMap.ker ((v n).comp u) :=
    fun x hx => LinearMap.mem_ker.mpr (by
      rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero])
  have rev : LinearMap.ker ((v n).comp u) ≤ LinearMap.ker u :=
    not_not.mp fun hne =>
      hmax _ ⟨_,_,(h n).comp hu,rfl⟩ (lt_of_le_not_ge le hne)
  refine ⟨n, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := hu y
  exact rev (show x ∈ _ from hy)

lemma eventually_some [IsNoetherianRing R] (hs : L.Reg s) (fin : (centerZeros f s).Finite) :
    ∃ n : ℕ, 0 < n ∧ (L^n).GloballyGenerated := by
  choose v surj gen using move f hs fin
  let := fun n : ℕ => (L^n).toMod.scalar f.spSections
  have := QC.FiniteFor.finite_H (finite_proper f) ((L^(0 : ℕ)).vb.fp) 1
  obtain ⟨n,hn⟩ := stabilize (A := R) (fun n => (L^n).toMod.H 1)
    (fun n => (v n).HLinear f.spSections 1) surj
  exact ⟨_,Nat.succ_pos n, gen n hn⟩

/-- Relative curve ampleness. -/
public theorem ample_section [SmoothOfRelativeDimension 1 f] [IsNoetherianRing R]
    [ConnectedSpace (f.fiber (closedPoint R))]
    (hs : L.Reg s)
    (nonempty : {x | f x = closedPoint R ∧ ¬ IsUnit (s x)}.Nonempty)
    (fin : {x | f x = closedPoint R ∧ ¬ IsUnit (s x)}.Finite) :
    L.IsAmple := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨n,hn,gg⟩ := eventually_some f hs fin
  obtain ⟨ι,_,a,ga⟩ := gg.exists_generates
  let b (i : Option ι) := i.elim (s^n) a
  have g : (L^n).Generates b := by
    constructor
    · rintro (_|i)
      · exact hs.pow _
      · exact ga.reg i
    · intro x
      obtain ⟨i,hi⟩ := ga.exists_isUnit x
      exact ⟨some i,hi⟩
  let U := PSpace.relChart (Sp R) (none : Option ι)
  let u := prod.lift f g.hom
  have pre : u ⁻¹ᵁ U = X.unitOpen s :=
    (g.preimage_relChart f none).trans (X.unitOpen_pow _ hn.ne')
  let T := (U : Set ↥(Sp R ⨯ PSpace (Option ι)))ᶜ
  have eq : {x | f x = closedPoint R ∧ u x ∈ T} =
      {x | f x = closedPoint R ∧ ¬ IsUnit (s x)} := by
    ext x
    change (_ ∧ ¬ (x ∈ u ⁻¹ᵁ U)) ↔ (_ ∧ _)
    rw [pre, hs.mem_unitOpen]
  have : IsFinite u := finite_by_slice f u prod.fst (prod.lift_fst ..)
    T (by rwa [eq]) (by rwa [eq])
  refine ⟨inferInstance, fun x => ?_⟩
  obtain ⟨i,hx⟩ := g.exists_isUnit x
  refine ⟨n,hn,b i, g.reg i,hx,?_⟩
  rw [←g.preimage_relChart f i]
  exact (PSpace.isAffineOpen_relChart ..).preimage u

end Curve

end OAI.NumberTheory.Transcendence.PeriodRelations.Proper
