module

public import OAI.NumberTheory.Transcendence.Geo.Scheme.Radicial
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Multiplicity
import OAI.NumberTheory.Transcendence.Geo.Cycle.Family
import OAI.NumberTheory.Transcendence.Geo.Scheme.FiniteFlat
import OAI.NumberTheory.Transcendence.Geo.Smooth.Shrink
import OAI.NumberTheory.Transcendence.Geo.PD.Equations
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Branch lemma

Étale-local isolation & flattening along a smooth divisor.
Used to count intersections in specialization.
-/

@[expose] public section

open CategoryTheory Limits
open scoped ENat

namespace AlgebraicGeometry

lemma Scheme.Hom.coheight_of_etale {X Y : Scheme} (g : X ⟶ Y) [Etale g] (x : X) :
    Order.coheight (g x) = Order.coheight x := by
  have : LocallyQuasiFinite g := by
    -- as MixedTate.AV.Division
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
    exact top_unique fun z _ => (g.etaleAt z).quasiFiniteAt
  exact g.coheight_of_flat_locallyQuasiFinite _

variable {X Y : Scheme.{0}}

/-- An étale-local model of `f` around `x`, with radicial fibers above `D`
and mapping into `S`. -/
structure BranchSquare (f : X ⟶ Y) (x : X) (D : Set Y) (S : Set X) where
  V : Scheme
  B : Scheme
  p : V ⟶ B
  i : V ⟶ X
  j : B ⟶ Y
  v : V
  w : i ≫ f = p ≫ j
  lift : i v = x
  eti : Etale i
  etj : Etale j
  rad : p.RadicialOver (j ⁻¹' D)
  maps : ∀ z, i z ∈ S

namespace BranchSquare

attribute [local instance] eti etj

variable {f : X ⟶ Y} {x : X} {D : Set Y} {S : Set X}
variable (b : BranchSquare f x D S)

lemma lift_base : b.j (b.p b.v) = f x := by
  rw [← Scheme.Hom.comp_apply, ← b.w, Scheme.Hom.comp_apply, b.lift]

include b
lemma shrink {T : Set X} (hx : x ∈ interior T) :
    ∃ c : BranchSquare f x D T, IsAffine c.V := by
  let U : b.V.Opens := ⟨_, isOpen_interior.preimage b.i.continuous (t := interior T)⟩
  let y : U := ⟨b.v, show b.i b.v ∈ _ by rwa [b.lift]⟩
  obtain ⟨R,r,_,z,hz⟩ := Scheme.exists_Spec_apply_eq (X := U) y
  let s := r ≫ U.ι
  refine ⟨⟨_,_,s ≫ b.p, s ≫ b.i, b.j, z, ?_, ?_, inferInstance, b.etj,
    b.rad.precomp s, fun t => interior_subset (r t).property⟩, ?_⟩
  · simp [b.w]
  · rw [Scheme.Hom.comp_apply, show s z = b.v from congrArg Subtype.val hz, b.lift]
  · exact inferInstanceAs (IsAffine (Spec _))

lemma finite [IsSeparated b.p] [LocallyOfFiniteType f] (hx : f x ∈ D) :
    ∃ c : BranchSquare f x D S, IsFinite c.p := by
  have : LocallyOfFiniteType (b.p ≫ b.j) := by rw [← b.w]; infer_instance
  have := locallyOfFiniteType_of_comp b.p b.j
  obtain ⟨U,g,_,_,V,_,v,_,hfin,hv⟩ := exists_etale_isCompl_of_quasiFiniteAt _ rfl
    (b.rad.quasiFiniteAt (x := b.v) (by rwa [Set.mem_preimage, b.lift_base]))
  refine ⟨⟨_,_,_, V.ι ≫ pullback.fst b.p g ≫ b.i, g ≫ b.j, v, ?_, ?_,
    inferInstance, inferInstance, ?_, fun _ => b.maps _⟩, hfin⟩
  · simp only [Category.assoc, b.w, pullback.condition_assoc]
  · erw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply, hv, b.lift]
  · exact (b.rad.baseChange (IsPullback.of_hasPullback b.p g)).precomp V.ι

def baseChange {W A : Scheme} {s : W ⟶ b.V} {q : W ⟶ A}
    {g : A ⟶ b.B} [Etale g] (sq : IsPullback s q b.p g) {z : W} (hz : s z = b.v) :
    BranchSquare f x D S where
  V := W
  B := A
  p := q
  i := s ≫ b.i
  j := g ≫ b.j
  v := z
  w := by rw [Category.assoc, b.w, sq.w_assoc]
  lift := by rw [Scheme.Hom.comp_apply, hz, b.lift]
  eti := by
    have : Etale s := MorphismProperty.of_isPullback (P := @Etale) sq.flip inferInstance
    infer_instance
  etj := inferInstance
  rad := b.rad.baseChange sq
  maps _ := b.maps _

variable {k : Type} [Field k]

lemma flat [IsFinite b.p] (π : Y ⟶ Sp k) [Smooth π]
    {C : Scheme} [IsAffine C] [IsIntegral C] (h : Y ⟶ C) [Flat (f ≫ h)]
    (hn : ¬ IsMax (h (f x))) (hd : Order.coheight (f x) ≤ 1) :
    ∃ c : BranchSquare f x D S, IsFinite c.p ∧ Flat c.p := by
  have := LocallyOfFiniteType.isLocallyNoetherian (b.j ≫ π)
  let y := b.p b.v
  have := (b.j ≫ π).isRegularLocalRing y
  have := IsRegularLocalRing.isDomain (b.B.Os y)
  have := Scheme.isPrincipalIdealRing_os_of_regular (x := y)
    (by rwa [← b.j.coheight_of_etale, b.lift_base])
  have : Flat (b.p ≫ b.j ≫ h) := by rw [← reassoc_of% b.w]; infer_instance
  obtain ⟨_,_,_,_,_,sq,_,⟨y',hy⟩,_,hp⟩ :=
    b.p.exists_flat_open_of_pid (b.j ≫ h) y (by rwa [Scheme.Hom.comp_apply, b.lift_base])
  obtain ⟨z,hz,-⟩ := Scheme.exists_preimage_of_isPullback sq b.v y' hy.symm
  exact ⟨b.baseChange sq hz, MorphismProperty.of_isPullback
    (P := @IsFinite) sq inferInstance, hp⟩

lemma const [IsFinite b.p] [Flat b.p] [IsLocallyNoetherian b.B] :
    ∃ c : BranchSquare f x D S, IsFinite c.p ∧ Flat c.p ∧ IsAffine c.B ∧
      ∀ t, c.p.finrank t = b.p.finrank (b.p b.v) := by
  have : LocallyOfFinitePresentation b.p :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let U : b.B.Opens :=
    ⟨_, b.p.isLocallyConstant_finrank.isOpen_fiber (b.p.finrank (b.p b.v))⟩
  obtain ⟨R,g,_,z,hz⟩ := Scheme.exists_Spec_apply_eq (X := U) ⟨b.p b.v,rfl⟩
  obtain ⟨w,hw,-⟩ := Scheme.Pullback.exists_preimage_pullback (g := g ≫ U.ι)
    b.v z (congrArg Subtype.val hz.symm)
  refine ⟨b.baseChange (.of_hasPullback _ _) hw, ?_⟩
  unfold baseChange; dsimp only
  exact ⟨inferInstance, inferInstance, inferInstance, fun t =>
    (Scheme.Hom.finrank_pullback_snd ..).trans (g t).property⟩

end BranchSquare

namespace Scheme

universe u

open IdealSheafData

variable {W Z : Scheme.{u}} (I : Z.IdealSheafData) (f : W ⟶ Z)

private lemma ker_fst :
    (pullback.fst f I.subschemeι).ker = I.comap f := by
  rw [ker_of_closed_pullback (IsPullback.of_hasPullback _ _),
    ker_subschemeι]

lemma IdealSheafData.colength_etale [Etale f] (x : W) :
    (I.comap f).colength x = I.colength (f x) := by
  by_cases hx : f x ∈ I.support
  · obtain ⟨y,hy⟩ := I.range_subschemeι.ge hx
    obtain ⟨z,rfl,-⟩ := Pullback.exists_preimage_pullback x y hy.symm
    rw [← ker_fst, Hom.colength_ker, ← Hom.comp_apply, pullback.condition,
      Hom.comp_apply, colength_subscheme]
    exact ((pullback.snd f I.subschemeι).etaleAt z).length_os
  · rw [colength_eq_zero.mpr hx, colength_eq_zero, support_comap]
    exact hx

lemma Hom.finrank_radicialOver [IsFinite f] [Flat f]
    {k : Type u} [Field k] [CharZero k] (π : Z ⟶ Sp k)
    (hr : f.RadicialOver I.support) (x : W) (hx : I.colength (f x) = 1) :
    (f.finrank (f x) : ℕ∞) = (I.comap f).colength x := by
  obtain ⟨y,hy⟩ := I.range_subschemeι.ge (colength_pos.mp (by rw [hx]; exact zero_lt_one))
  obtain ⟨z,rfl,-⟩ := Pullback.exists_preimage_pullback x y hy.symm
  rw [← Hom.comp_apply, pullback.condition, Hom.comp_apply] at hx ⊢
  rw [colength_subscheme, Module.length_eq_one_iff] at hx
  rw [← finrank_pullback_snd, ← ker_fst, colength_ker]
  let p := pullback.snd f I.subschemeι
  have : UniversallyInjective p :=
    ((hr.baseChange (IsPullback.of_hasPullback f I.subschemeι)).mono
      (fun t _ => I.range_subschemeι.le ⟨t,rfl⟩)).universallyInjective
  have := charZero_residueField (I.subschemeι ≫ π) (p z)
  have := (I.subscheme.res (p z)).charZero
  apply p.finrank_of_universallyInjective
  rw [IsLocalRing.isField_iff_maximalIdeal_eq]
  exact (eq_bot_or_eq_top _).resolve_right Ideal.IsPrime.ne_top'

end Scheme

namespace BranchSquare

open Scheme.IdealSheafData

attribute [local instance] eti etj

variable {k : Type} [Field k] [CharZero k]

/-- Branch lemma. Suppose `Y` smooth, `x` over the generic point of
a divisor `I` with colength one there, the source flat over
a common base in which `x` has non-generic image.
If we have étale-locally isolated a branch over the divisor,
then étale-locally we can isolate one which in addition is finite
flat of constant degree, equal to the colength of the pullback divisor. -/
lemma exists_finite_flat {I : Y.IdealSheafData} {x : X} {f : X ⟶ Y} [LocallyOfFiniteType f]
    (b : BranchSquare f x I.support Set.univ) (π : Y ⟶ Sp k) [Smooth π]
    {C : Scheme} [IsAffine C] [IsIntegral C] (h : Y ⟶ C) [Flat (f ≫ h)]
    (hn : ¬ IsMax (h (f x))) (hd : Order.coheight (f x) ≤ 1)
    (hl : I.colength (f x) = 1)
    {S : Set X} (hx : x ∈ interior S) :
    ∃ c : BranchSquare f x I.support S, IsFinite c.p ∧ Flat c.p ∧ IsAffine c.B ∧
      ∀ t, (c.p.finrank t : ℕ∞) = (I.comap f).colength x := by
  obtain ⟨d,_⟩ := b.shrink hx
  obtain ⟨e,_⟩ := d.finite (colength_pos.mp (by rw [hl]; exact zero_lt_one))
  obtain ⟨a,_,_⟩ := e.flat π h hn hd
  have := LocallyOfFiniteType.isLocallyNoetherian (a.j ≫ π)
  obtain ⟨c,h₁,h₂,h₃,h₄⟩ := a.const
  refine ⟨c,h₁,h₂,h₃,fun t => ?_⟩
  have hr : a.p.RadicialOver (I.comap a.j).support := by
    rw [support_comap]; exact a.rad
  rw [h₄, a.p.finrank_radicialOver _ (a.j ≫ π) hr _
      (by rw [colength_etale, a.lift_base, hl]),
    ← comap_comp, ← a.w, comap_comp, colength_etale, a.lift]

end BranchSquare

universe v

/-- If `i` is étale, any partial section on an immersed locus
has relatively open image above that locus. -/
lemma Scheme.Hom.range_section_etale {S V T : Scheme.{v}}
    (s : S ⟶ V) (i : V ⟶ T) [Etale i]
    (u : S ⟶ T) [IsPreimmersion u] (e : s ≫ i = u) :
    ∃ W : V.Opens, Set.range s = ↑W ∩ i ⁻¹' (Set.range u) := by
  let g := pullback.lift s (𝟙 S) (e.trans (Category.id_comp u).symm)
  let j := pullback.fst i u
  have eg : g ≫ j = s := pullback.lift_fst ..
  have : Etale g := by
    have : Etale (g ≫ pullback.snd i u) := by
      rw [pullback.lift_snd]; infer_instance
    exact Etale.of_comp _ (pullback.snd i u)
  obtain ⟨W,hW,eW⟩ := j.isEmbedding.isInducing.isOpen_iff.mp g.isOpenMap.isOpen_range
  refine ⟨⟨W,hW⟩, ?_⟩
  rw [← eg, show ⇑(g ≫ j) = j ∘ g from rfl, Set.range_comp, ← eW,
      Set.image_preimage_eq_inter_range]
  rw [Pullback.range_fst]
  rfl

/-- Initial branch from an étale model of the special support. -/
lemma BranchSquare.seed (f : X ⟶ Y) {D : Set Y} {x : X} (hx : f x ∈ D)
    {Z T : Scheme} (u : Z ⟶ X) [IsPreimmersion u] (hu : Set.range u = f ⁻¹' D)
    (r : Y ⟶ T) [Etale (u ≫ f ≫ r)] :
    Nonempty (BranchSquare f x D Set.univ) := by
  let ℓ := u ≫ f ≫ r
  let i := pullback.fst (f ≫ r) ℓ
  let q := pullback.snd (f ≫ r) ℓ
  let j := pullback.fst r ℓ
  let p := pullback.lift (i ≫ f) q
    (show (i ≫ f) ≫ r = q ≫ ℓ from (Category.assoc ..).trans pullback.condition)
  have w : p ≫ j = i ≫ f := pullback.lift_fst ..
  have w' : p ≫ pullback.snd r ℓ = q := pullback.lift_snd ..
  let s := pullback.lift u (𝟙 Z) (show u ≫ f ≫ r = _ from (Category.id_comp ℓ).symm)
  have es : s ≫ i = u := pullback.lift_fst ..
  have es' : s ≫ q = 𝟙 _ := pullback.lift_snd ..
  have : SurjectiveOnStalks s := by
    have : SurjectiveOnStalks (s ≫ q) := by rw [es']; infer_instance
    exact .of_comp _ q
  obtain ⟨V,hV⟩ := s.range_section_etale i u es
  obtain ⟨z,hz⟩ := hu.ge hx
  refine ⟨⟨V, _, V.ι ≫ p, V.ι ≫ i, j, ⟨s z,(hV.le ⟨z,rfl⟩).1⟩, ?_, ?_,
    inferInstance, inferInstance, ?_, fun _ => trivial⟩⟩
  · rw [Category.assoc, Category.assoc, w]
  · exact show (s ≫ i) z = x from by rw [es,hz]
  intro K _ a b ha hab
  rw [← Scheme.pt.support_pt] at ha
  apply Scheme.pt.ext
  rw [← cancel_mono V.ι, ← Scheme.pt.hom_pt, ← Scheme.pt.hom_pt]
  have lift (c : Scheme.pt V K) (hc : ((V.ι ≫ p).pt c).support ∈ j ⁻¹' D) :
      s.pt (q.pt (V.ι.pt c)) = V.ι.pt c := by
    obtain ⟨z',hz'⟩ := show (V.ι.pt c).support ∈ Set.range s by
      rw [Scheme.pt.support_pt, hV, hu]
      exact ⟨c.support.property, show (i ≫ f) _ ∈ D from by rw [← w]; exact hc⟩
    obtain ⟨d,_,hd⟩ := Scheme.pt.exists_of_surjective_mapRes s
      (s.bijective_mapRes z').surjective hz'.symm
    rw [← hd, ← Scheme.pt.pt_comp s q, es', Scheme.pt.pt_id]
  rw [← lift a ha, ← lift b (hab ▸ ha), ← w', Scheme.pt.pt_comp p, Scheme.pt.pt_comp p,
      ← Scheme.pt.pt_comp V.ι p, ← Scheme.pt.pt_comp V.ι p, hab]

end AlgebraicGeometry
