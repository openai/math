module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Patches
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Count
import OAI.NumberTheory.Transcendence.Geo.PD.Equations
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import OAI.NumberTheory.Transcendence.Geo.Ideal.Vanishing

/-! # Patch geometry for specialization -/

@[expose] public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence TopologicalSpace

namespace AlgebraicGeometry.SFT

variable {k : Type} [Field k] {X Y L : SchFT k} {a : ℕ} {Z : Closeds X.X}

namespace CycleTest

abbrev locus (t : X.CycleTest a Z) := t.U.redSub t.W
abbrev incl (t : X.CycleTest a Z) : t.locus ⟶ t.U := t.U.redImm t.W

lemma exists_proj (t : X.CycleTest a Z) :
    ∃ (t' : X.CycleTest a Z), t'.x = t.x ∧ ∃ (L : SchFT k) (ℓ : t'.U ⟶ L),
      Smooth L.π ∧ Etale (t'.incl ≫ ℓ).hom := by
  obtain ⟨y,hy⟩ := (range_redImm ..).ge t.generic.mem
  have := t.thom.smooth_closed
  obtain ⟨V,hV,g,hg,w⟩ := (t.locus.π.smoothAt y).exists_affineSpace
  obtain ⟨O,ho,eo⟩ := t.incl.hom.isEmbedding.isInducing.isOpen_iff.mp V.isOpen
  obtain ⟨A,hA,hgen,hAO⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨O,ho⟩)
    (show t.gen ∈ O from hy ▸ eo.ge hV)
  let v := t.U.openImm A
  let t' := t.restr v ⟨_, hgen⟩ rfl
  obtain ⟨r,hr⟩ : ∃ r, IsPullback t'.incl r v t.incl := v.red_sq rfl
  have h := isPullback_hom hr
  have : IsOpenImmersion r.hom :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) h
      (inferInstanceAs (IsOpenImmersion v.hom))
  have hrV : Set.range r.hom ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨z,rfl⟩
    apply eo.le
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← h.w, Scheme.Hom.comp_apply]
    exact hAO (t'.incl.hom z).property
  let q := IsOpenImmersion.lift V.ι r.hom hrV
  let N := ULift.{0} (Fin (t.locus.π.rdim y))
  let ℓ : t'.locus ⟶ affSpace N (Sp k) := ⟨q ≫ g, by
    change (_ ≫ g) ≫ 𝔸(_;_) ↘ _ = _
    rw [Category.assoc, w, IsOpenImmersion.lift_fac_assoc, r.over]⟩
  have : IsAffine t'.U.X := hA
  choose z hz using fun i =>
    (IsClosedImmersion.isAffine_surjective_of_isAffine t'.incl.hom).2 (ℓ.affCoord i)
  have eq : t'.incl ≫ t'.U.toAffSpace z = ℓ := by
    apply affSpace_ext
    simpa only [affCoord_comp, affCoord_toAffSpace]
  refine ⟨t',rfl,_,t'.U.toAffSpace z,
    inferInstanceAs (Smooth (𝔸(N; Sp k) ↘ Sp k)), ?_⟩
  rw [eq]
  exact inferInstanceAs (Etale (q ≫ g))

end CycleTest

namespace Family

def cyl (f : X ⟶ Y) : X.cylinder ⟶ Y.cylinder := prodMap f (𝟙 _)

@[reassoc (attr := simp)] lemma cyl_fst (f : X ⟶ Y) :
    cyl f ≫ fst _ _ = fst _ _ ≫ f := by simp [cyl]

@[reassoc (attr := simp)] lemma cyl_snd (f : X ⟶ Y) :
    cyl f ≫ snd _ _ = snd _ _ := by simp [cyl]

instance (f : X ⟶ Y) [IsOpenImmersion f.hom] : IsOpenImmersion (cyl f).hom := by
  have sq : IsPullback (cyl f).hom (fst _ _).hom (fst _ _).hom f.hom := by
    refine IsPullback.of_right ?_ (by rw [← comp_hom, cyl_fst]; rfl) (prod_pb Y _).flip
    rw [← comp_hom, cyl_snd, f.over]
    exact (prod_pb X _).flip
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance

@[reassoc]
lemma face_cyl (f : X ⟶ Y) (n : ℕ) :
    X.face n ≫ cyl f = f ≫ Y.face n := by
  apply prod_ext
  · simp
  rw [Category.assoc, Category.assoc, cyl_snd, face_snd, face_snd]
  apply affSpace_ext; simp

open Scheme.IdealSheafData

lemma faceDiv_eq (X : SchFT k) (n : ℕ) :
    faceDiv X n = (endpoint k n).hom.ker.comap (snd _ _).hom :=
  ker_of_closed_pullback (isPullback_hom (face_sq X n))

lemma faceDiv_comap (f : X ⟶ Y) (n : ℕ) :
    (faceDiv Y n).comap (cyl f).hom = faceDiv X n := by
  rw [faceDiv_eq, faceDiv_eq, ← comap_comp, ← comp_hom, cyl_snd]

lemma range_face (X : SchFT k) (n : ℕ) :
    Set.range (X.face n).hom = (faceDiv X n).support :=
  Set.ext fun _ => ((X.face n).hom.mem_support_ker _).symm

lemma mem_faceDiv (f : X ⟶ Y) (n : ℕ) (z : X.cylinder.X) :
    (cyl f).hom z ∈ (faceDiv Y n).support ↔ z ∈ (faceDiv X n).support := by
  rw [← faceDiv_comap f n, support_comap]; rfl

variable (p : X.Family a) (n : ℕ)

abbrev suppFace := (X.face n).preclosed p.cycle.support

variable (t : X.CycleTest a (p.suppFace n))

abbrev suppT := (cyl t.u).preclosed p.cycle.support

abbrev T := t.U.cylinder.redSub (p.suppT n t)

abbrev j : p.T n t ⟶ t.U.cylinder := t.U.cylinder.redImm (p.suppT n t)

lemma pre_suppT : (t.U.face n).preclosed (p.suppT n t) = t.W := by
  rw [suppT, ← preclosed_comp, face_cyl]
  rfl

def special : t.locus ⟶ p.T n t := (t.U.face n).closedSub _ _ (by
  let I := (vanishingIdeal (p.suppT n t)).comap (t.U.face n).hom
  have h : t.W = I.support := by
    rw [← p.pre_suppT n t, support_comap,
      SetLike.coe_injective (coe_support_vanishingIdeal _)]
  rw [h, vanishingIdeal_support]
  exact I.le_radical)

@[reassoc]
lemma special_j : p.special n t ≫ p.j n t = t.incl ≫ t.U.face n :=
  (t.U.face n).closedSub_imm ..

instance : IsClosedImmersion (p.special n t).hom := by
  have : IsClosedImmersion ((p.special n t).hom ≫ (p.j n t).hom) := by
    rw [← comp_hom, special_j, comp_hom]; infer_instance
  exact .of_comp _ (p.j n t).hom

lemma range_special :
    Set.range (p.special n t).hom = (p.j n t).hom ⁻¹' (faceDiv t.U n).support := by
  rw [← range_face]
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← comp_hom, special_j]
    exact ⟨_,rfl⟩
  rintro ⟨x,e⟩
  have hx : x ∈ t.W := by
    rw [← p.pre_suppT n t]
    change (t.U.face n).hom x ∈ p.suppT n t
    exact (range_redImm _ _).le ⟨z,e.symm⟩
  obtain ⟨s,rfl⟩ := (range_redImm _ _).ge hx
  refine ⟨s,(p.j n t).hom.isEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, ← comp_hom, special_j]
  exact e

attribute [local instance] CycleTest.isOpen smooth_cylinder

lemma open_total :
    ∃ v : p.T n t ⟶ p.total, IsOpenImmersion v.hom ∧
      p.j n t ≫ cyl t.u = v ≫ p.incl := by
  obtain ⟨v,h⟩ := (cyl t.u).red_sq (Z := p.cycle.support) rfl
  exact ⟨v, MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_hom h) inferInstance, h.w⟩

lemma flat_T :
    Flat ((p.j n t).hom ≫ (snd _ _).hom) := by
  obtain ⟨v,_,hv⟩ := p.open_total n t
  rw [← comp_hom, ← cyl_snd t.u, reassoc_of% hv, ← proj, comp_hom]
  infer_instance

abbrev divTotal := (faceDiv X n).comap p.incl.hom

lemma divTotal_eq : p.divTotal n = (p.fiberFace n).hom.ker :=
  (ker_of_closed_pullback (isPullback_hom (p.fiber_sq n)).flip).symm

variable [Smooth X.π]

lemma total_mult {z : p.total.X}
    (hz : p.incl.hom z = (X.face n).hom t.x) :
    Order.coheight z = 1 ∧ ∃ m : ℕ, 0 < m ∧
      (p.eval n).coeff t.x = m ∧ (p.divTotal n).colength z = m := by
  obtain ⟨y,hy,rfl⟩ := Scheme.exists_preimage_of_isPullback
    (isPullback_hom (p.fiber_sq n)) t.x z hz.symm
  have h := p.coheight_fiberIncl n y
  rw [hy, t.coheight] at h
  have hy0 : Order.coheight y = 0 :=
    (WithTop.add_right_inj (ENat.natCast_ne_top a)).mp (h.symm.trans (zero_add _).symm)
  obtain ⟨-,m,hm,hl,hc⟩ := p.coeff_eval n y (Order.coheight_eq_zero.mp hy0)
  have := instLocallyNoetherian p.total
  rw [Scheme.Hom.coheight_of_cartier _ (p.fiberFace_cartier n), hy0, zero_add,
    ← hy, divTotal_eq, Scheme.Hom.colength_ker]
  exact ⟨rfl,m,hm,hc,hl⟩

variable (ℓ : t.U ⟶ L)

abbrev projT : p.T n t ⟶ L.cylinder := p.j n t ≫ cyl ℓ

lemma mult {s : t.locus.X} (hs : t.incl.hom s = t.gen) :
    Order.coheight ((p.special n t).hom s) = 1 ∧ ∃ m : ℕ, 0 < m ∧
      (p.eval n).coeff t.x = m ∧
      ((faceDiv L n).comap (p.projT n t ℓ).hom).colength ((p.special n t).hom s) = m := by
  obtain ⟨v,_,hv⟩ := p.open_total n t
  rw [projT, comp_hom, comap_comp, faceDiv_comap, ← faceDiv_comap t.u,
    ← comap_comp, ← comp_hom, hv, comp_hom, comap_comp, colength_etale,
    ← v.hom.coheight_of_etale]
  apply p.total_mult n t
  rw [← Scheme.Hom.comp_apply, ← comp_hom, ← hv, ← Scheme.Hom.comp_apply, ← comp_hom,
    special_j_assoc, face_cyl, comp_hom, Scheme.Hom.comp_apply, hs]; rfl

/-- Étale away from the face, plus local analytic count on it,
throughout the support in an open `O` through the marked point. -/
structure CountData (m : ℕ) where
  O : t.U.cylinder.X.Opens
  mem : (t.U.face n).hom t.gen ∈ O
  etale (z : (p.T n t).X) : (p.j n t).hom z ∈ O →
    (p.projT n t ℓ).hom z ∉ (faceDiv L n).support → (p.projT n t ℓ).hom.EtaleAt z
  count {s : (Sp k).pt ℂ} (z : (p.T n t).pt s) : (p.j n t).hom z.val.support ∈ O →
    (p.projT n t ℓ).hom z.val.support ∈ (faceDiv L n).support →
      LocalCount (p.projT n t ℓ).pt z {y | y.val.support ∈ (faceDiv L n).support} m

lemma exists_countData [CharZero k] [Smooth L.π] [Etale (t.incl ≫ ℓ).hom] :
    ∃ m : ℕ, 0 < m ∧ (p.eval n).coeff t.x = m ∧ Nonempty (p.CountData n t ℓ m) := by
  obtain ⟨s,hs⟩ := (range_redImm ..).ge t.generic.mem
  obtain ⟨hd,m,hp,hc,hl⟩ := p.mult n t ℓ hs
  have hmax : IsMax s := by
    intro y _
    rw [← t.incl.hom.le_iff_of_isPreimmersion, hs]
    exact t.generic.specializes ((range_redImm ..).le ⟨y,rfl⟩)
  have : Flat ((p.projT n t ℓ).hom ≫ (snd _ _).hom) := by
    rw [projT, ← comp_hom, Category.assoc, cyl_snd, comp_hom]
    exact p.flat_T n t
  obtain ⟨U,hU,hE,hC⟩ := face_count (p.projT n t ℓ) n (p.special n t)
    (t.incl ≫ ℓ)
    (by rw [projT, special_j_assoc, face_cyl, Category.assoc])
    (by rw [range_special]; exact Set.ext fun z => (mem_faceDiv ℓ n _).symm)
    hmax hd.le hl
  obtain ⟨W,ho,e⟩ := (p.j n t).hom.isEmbedding.isInducing.isOpen_iff.mp U.isOpen
  refine ⟨m,hp,hc,⟨⟨⟨W,ho⟩, ?_, fun z h => hE z (e.le h), fun z h => hC z (e.le h)⟩⟩⟩
  rw [← hs, ← Scheme.Hom.comp_apply, ← comp_hom, ← special_j]
  exact e.ge hU

omit [Smooth X.π] in
lemma generic_support : IsGenericPoint p.generic p.cycle.support := by
  rw [← p.support_ideal]; exact p.generic_spec

omit [Smooth X.π] in
lemma generic_off : p.generic ∉ (faceDiv X n).support := by
  rw [faceDiv_eq, support_comap]
  intro h
  obtain ⟨z,hz⟩ := ((endpoint k n).hom.mem_support_ker _).mp h
  apply endpoint_not_isMax n z
  rw [hz]
  intro y _
  exact specializes_iff_mem_closure.mpr (p.horizontal y)

namespace CountData

variable {p n t ℓ} {m : ℕ} (b : p.CountData n t ℓ m)

abbrev off := b.O ⊓ (faceDiv t.U n).support.compl
abbrev good := t.U.cylinder.openSub b.off
abbrev openImm : b.good ⟶ t.U.cylinder := t.U.cylinder.openImm b.off
abbrev toX : b.good ⟶ X.cylinder := b.openImm ≫ cyl t.u
abbrev supp := b.openImm.preclosed (p.suppT n t)

omit [Smooth X.π] in
instance : IsOpenImmersion b.toX.hom := by
  rw [toX, comp_hom]; infer_instance

omit [Smooth X.π] in
lemma etale_good :
    Etale (b.good.redImm b.supp ≫ b.openImm ≫ cyl ℓ).hom := by
  obtain ⟨v,h⟩ := b.openImm.red_sq (Z := p.suppT n t) rfl
  have : IsOpenImmersion v.hom :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_hom h) inferInstance
  rw [h.w_assoc, comp_hom, ← projT, Scheme.Hom.etale_iff_forall_etaleAt]
  intro x
  have hx : (p.j n t).hom (v.hom x) ∈ b.off := by
    rw [← Scheme.Hom.comp_apply, ← (isPullback_hom h).w, Scheme.Hom.comp_apply]
    exact Subtype.property _
  exact (v.hom.etaleAt _).comp (b.etale _ hx.1 (fun he => hx.2 ((mem_faceDiv ℓ n _).mp he)))

omit [Smooth X.π] in
lemma exists_generic : p.generic ∈ Set.range b.toX.hom := by
  let z := (t.U.face n).hom t.gen
  have hz : (cyl t.u).hom z ∈ p.cycle.support := by
    rw [show z = _ from rfl, ← Scheme.Hom.comp_apply, ← comp_hom, face_cyl]
    exact t.mem
  obtain ⟨g,hO,hg⟩ := (p.generic_support.specializes hz).mem_open
    ((cyl t.u).hom.isOpenEmbedding.isOpenMap b.O b.O.isOpen)
    (show _ ∈ (cyl t.u).hom '' b.O from ⟨z,b.mem,rfl⟩)
  have go : g ∉ (faceDiv t.U n).support := by
    rw [← mem_faceDiv t.u n, hg]
    exact p.generic_off n
  exact ⟨⟨g,hO,go⟩, hg⟩

def goodTest [Smooth L.π] : X.cylinder.CycleTest a p.cycle.support :=
  let z := b.exists_generic.choose
  have h : b.toX.hom z = p.generic := b.exists_generic.choose_spec
  have hg := b.toX.generic_preclosed (h.symm ▸ p.generic_support)
  haveI : Smooth b.good.π := by rw [← b.toX.over]; infer_instance
  haveI : Smooth (b.good.redSub (b.toX.preclosed p.cycle.support)).π := by
    have := b.etale_good
    change Smooth (b.good.redSub b.supp).π
    rw [← (b.good.redImm b.supp ≫ b.openImm ≫ cyl ℓ).over]
    infer_instance
  ⟨_, b.toX, inferInstance, (redThom_iff hg).mpr (by
    rw [← coheight_eq_of_isOpenImmersion b.toX.hom, h]; exact p.codim), z, hg⟩

lemma good_coeff [Smooth L.π] : p.cycle.coeff b.goodTest.x = 1 := by
  have h : b.goodTest.x = p.generic := b.exists_generic.choose_spec
  rw [h, cycle, Cycles.coeff_prime, ite_eq_left rfl]

abbrev cut : t.U.X.Opens := (t.U.face n).hom ⁻¹ᵁ b.O
abbrev cutImm := t.U.openImm b.cut

def cutTest : X.CycleTest a (p.suppFace n) :=
  t.restr b.cutImm ⟨_, b.mem⟩ rfl

end CountData

end Family

end AlgebraicGeometry.SFT
