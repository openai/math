module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.MoreSite
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
public import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Geo.Point.Rational
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import OAI.NumberTheory.Transcendence.Geo.Smooth.Shrink
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty

/-!
# Testing conditions on complex points

For working in the smooth site over ℚ. Notably, Nisnevich excision
and Galois conditions can be checked just on complex points.

Here `cp` is a shorthand for complex points, and testing at them is
quite powerful because the support map is surjective.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open Cardinal

variable {X Y Z : Scheme.{0}}

private lemma emb_complex (K : Type) [Field K] [Algebra ℚ K]
    [Algebra.EssFiniteType ℚ K] : Nonempty (K →ₐ[ℚ] ℂ) := by
  apply OAI.NumberTheory.Transcendence.Fields.algHom_trdeg
  rw [lift_id, lift_id]
  let A := Algebra.EssFiniteType.subalgebra ℚ K
  have : Algebra.IsAlgebraic A K :=
    IsLocalization.isAlgebraic K (Algebra.EssFiniteType.submonoid ℚ K)
  rw [← trdeg_add_eq ℚ A, trdeg_eq_zero (R := A), add_zero]
  refine le_trans (trdeg_lt_aleph0_of_finiteType (R := ℚ) (S := A)).le ?_
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have h : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  rw [← ht.cardinalMk_eq_trdeg,
    ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0 h]
  exact h.le

lemma complex_point (p : X ⟶ Sp ℚ) [LocallyOfFiniteType p] (x : X) :
    ∃ a : X.pt ℂ, a.support = x := by
  let := (p.pt (X.ptRes x)).toRingHom.toAlgebra
  have : Algebra.EssFiniteType ℚ (X.residueField x) := (p.fpAt x).essFiniteType_res
  obtain ⟨f⟩ := emb_complex (X.residueField x)
  exact ⟨(X.ptRes x).map f.toRingHom, by rw [Scheme.pt.support_map]; simp⟩

lemma surjective_of_complex (f : X ⟶ Y) (p : Y ⟶ Sp ℚ) [LocallyOfFiniteType p]
    (h : Function.Surjective (f.pt : X.pt ℂ → _)) :
    Surjective f := by
  refine ⟨fun y => ?_⟩
  obtain ⟨y, rfl⟩ := p.complex_point y
  obtain ⟨x,rfl⟩ := h y
  exact ⟨_,rfl⟩

lemma open_of_etale_complex (f : X ⟶ Y) (p : Y ⟶ Sp ℚ) [LocallyOfFiniteType p]
    [Etale f] (h : Function.Injective (f.pt : X.pt ℂ → _)) : IsOpenImmersion f := by
  have : IsIso (pullback.diagonal f) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, surjective_of_complex _ (pullback.fst f f ≫ f ≫ p) (fun x => ?_)⟩
    have e : (pullback.fst f f).pt x = (pullback.snd f f).pt x := by
      apply h
      change (pullback.fst f f ≫ f).pt x = (pullback.snd f f ≫ f).pt x
      rw [pullback.condition]
    refine ⟨(pullback.fst f f).pt x, Scheme.pt.ext ?_⟩
    change (x.hom ≫ _) ≫ _ = _
    apply pullback.hom_ext
    · simp
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      exact congrArg Scheme.pt.hom e
  have : Mono f := by
    change (MorphismProperty.monomorphisms _) f
    rw [← MorphismProperty.diagonal_isomorphisms]
    exact this
  exact IsOpenImmersion.of_flat_of_mono f

lemma iso_of_etale_complex (f : X ⟶ Y) (p : Y ⟶ Sp ℚ) [LocallyOfFiniteType p]
    [Etale f] (h : Function.Bijective (f.pt : X.pt ℂ → _)) : IsIso f :=
  (isIso_iff_isOpenImmersion_and_surjective _).mpr
    ⟨open_of_etale_complex _ p h.1, surjective_of_complex _ p h.2⟩

lemma unique_iff_snd (f : X ⟶ Y) (g : Z ⟶ Y) (R : Type) [CommRing R] :
    (∀ z : Z.pt R, ∃! x, f.pt x = g.pt z) ↔
    Function.Bijective ((pullback.snd f g).pt (A := R)) := by
  have e := IsPullback.of_hasPullback f g
  constructor
  · intro h
    constructor
    · intro a b hab
      exact e.pt_ext ((h _).unique (e.pt_comm a) (by rw [e.pt_comm, hab])) hab
    intro z
    obtain ⟨x,hx⟩ := (h z).exists
    exact ⟨e.ptLift x z hx, e.ptLift_snd ..⟩
  · intro h z
    obtain ⟨x,rfl⟩ := h.2 z
    refine ⟨_,e.pt_comm x, fun y hy => ?_⟩
    exact (e.ptLift_fst y _ hy).symm.trans
      (congrArg _ (h.1 (e.ptLift_snd ..)))

open Scheme.IdealSheafData in
lemma nis_complex (i : Z ⟶ Y) (f : X ⟶ Y) (p : Y ⟶ Sp ℚ) [LocallyOfFiniteType p]
    [IsOpenImmersion i] [Etale f]
    (h : ∀ y : Y.pt ℂ, y ∉ Set.range i.pt → ∃! x, f.pt x = y) :
    IsNisExcision i f := by
  let g := (vanishingIdeal i.opensRange.compl).subschemeι
  have mem {K : Type} [Field K] (y : Y.pt K) :
      y ∈ Set.range g.pt ↔ y ∉ Set.range i.pt := by
    rw [range_pt_support, range_pt_support]
    simp [g]
  have : IsIso (pullback.snd f g) := by
    apply iso_of_etale_complex _ (g ≫ p)
    rw [← unique_iff_snd]
    exact fun z => h _ ((mem _).mp ⟨z,rfl⟩)
  refine ⟨inferInstance, inferInstance, fun y hy => ?_⟩
  obtain ⟨z,rfl⟩ := (mem _).mpr hy
  exact (unique_iff_snd f g _).mpr (pt_bijective _) z

lemma eq_pt_iff_support_range {K : Type} [Field K] (f g : X ⟶ Y)
    [Y.IsSeparated] (x : X.pt K) :
    f.pt x = g.pt x ↔ x.support ∈ Set.range (equalizer.ι f g) := by
  rw [← Set.mem_preimage (f := Scheme.pt.support), ← range_pt_support]
  constructor
  · intro h
    exact ⟨⟨equalizer.lift x.hom (congrArg Scheme.pt.hom h)⟩, Scheme.pt.ext (equalizer.lift_ι ..)⟩
  · rintro ⟨x,rfl⟩
    rw [← Scheme.pt.pt_comp, equalizer.condition, Scheme.pt.pt_comp]

lemma gal_complex (f : X ⟶ Y) (p : Y ⟶ Sp ℚ) [LocallyOfFiniteType p]
    [LocallyOfFiniteType f] [X.IsSeparated] {I : Type} (σ : I → (X ⟶ X))
    (h : ∀ x y : X.pt ℂ, f.pt x = f.pt y → ∃! i, (σ i).pt x = y)
    {K : Type} [Field K] (x y : X.pt K) (e : f.pt x = f.pt y) :
    ∃! i, (σ i).pt x = y := by
  have pb := IsPullback.of_hasPullback f f
  obtain ⟨z,hz⟩ := (pullback.fst f f ≫ f ≫ p).complex_point (pb.ptLift x y e).support
  refine (existsUnique_congr (fun i => ?_)).mp (h _ _ (pb.pt_comm z))
  rw [← Scheme.pt.pt_comp, eq_pt_iff_support_range, hz, ← eq_pt_iff_support_range,
    Scheme.pt.pt_comp, pb.ptLift_fst, pb.ptLift_snd]

end AlgebraicGeometry.Scheme.Hom

namespace OAI.NumberTheory.Transcendence.SmFT

/-! ## Complex points -/

variable {X Y Z B : SmFT ℚ}

abbrev cp (X : SmFT ℚ) := X.toSFT.pt (Sp.pt (algebraMap ℚ ℂ))

def Hom.cp (f : X ⟶ Y) (x : X.cp) : Y.cp := f.base.pt x

@[simp] lemma cp_id (x : X.cp) : (𝟙 X : X ⟶ X).cp x = x := SFT.pt_id _

lemma cp_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.cp) :
    (f ≫ g).cp x = g.cp (f.cp x) := SFT.pt_comp ..

lemma congr_cp {f g : X ⟶ Y} (h : f = g) (x : X.cp) : f.cp x = g.cp x := by rw [h]

lemma comm_cp {f : X ⟶ Y} {g : Y ⟶ B} {i : X ⟶ Z} {j : Z ⟶ B}
    (h : f ≫ g = i ≫ j) (x : X.cp) : g.cp (f.cp x) = j.cp (i.cp x) := by
  rw [← cp_comp, h, cp_comp]

lemma fac_cp {f : X ⟶ Y} {g : Y ⟶ Z} {i : X ⟶ Z}
    (h : f ≫ g = i) (x : X.cp) : g.cp (f.cp x) = i.cp x := by
  rw [← cp_comp, h]

def cp.supp (x : X.cp) : X.X := x.val.support

lemma supp_cp (f : X ⟶ Y) (x : X.cp) :
    (f.cp x).supp = f.base.hom x.supp := rfl

lemma cp_ext {f g : X ⟶ Y} (h : ∀ x, f.cp x = g.cp x) : f = g := by
  have := Smooth.isReduced X.π
  exact Hom.ext (SFT.Hom.ext_geom _ h)

lemma exists_cp_val (X : SmFT ℚ) (x : X.X.pt ℂ) : ∃ a : X.cp, a.val = x :=
  ⟨⟨x,Subsingleton.elim ..⟩, rfl⟩

lemma cp_surj (X : SmFT ℚ) (x : X.X) : ∃ a : X.cp, a.supp = x := by
  obtain ⟨y,rfl⟩ := X.π.complex_point x
  obtain ⟨a,rfl⟩ := X.exists_cp_val y
  exact ⟨a,rfl⟩

lemma Hom.mem_range_cp (f : X ⟶ Y) (y : Y.cp) :
    y ∈ Set.range f.cp ↔ y.supp ∈ Set.range f.base.hom := f.base.ac_mem_range y

lemma Hom.inj_cp (f : X ⟶ Y) [Mono f.base.hom] : Function.Injective f.cp :=
  fun _ _ h => Subtype.ext (f.base.hom.pt_injective (congrArg Subtype.val h))

lemma surjective_of_cp (f : X ⟶ Y) (h : Function.Surjective f.cp) :
    Surjective f.base.hom := by
  refine ⟨fun y => ?_⟩
  obtain ⟨y,rfl⟩ := Y.cp_surj y
  exact (f.mem_range_cp y).mp (h y)

lemma etale_of_cp (f : X ⟶ Y) (h : ∀ x : X.cp, f.base.hom.EtaleAt x.supp) :
    Etale f.base.hom := by
  rw [Scheme.Hom.etale_iff_forall_etaleAt]
  intro x
  obtain ⟨x,rfl⟩ := X.cp_surj x
  exact h x

lemma open_of_cp (f : X ⟶ Y) [Etale f.base.hom] (h : Function.Injective f.cp) :
    IsOpenImmersion f.base.hom := by
  apply Scheme.Hom.open_of_etale_complex _ Y.π
  intro x y e
  obtain ⟨x,rfl⟩ := X.exists_cp_val x
  obtain ⟨y,rfl⟩ := X.exists_cp_val y
  exact congrArg Subtype.val (h (Subtype.ext e))

lemma iso_of_cp (f : X ⟶ Y) [Etale f.base.hom] (h : Function.Bijective f.cp) :
    IsIso f := by
  have : IsIso f.base.hom := (isIso_iff_isOpenImmersion_and_surjective _).mpr
    ⟨open_of_cp _ h.1, surjective_of_cp _ h.2⟩
  have := SFT.isIso_of_hom f.base
  exact isIso_of_base _

lemma nis_of_cp (i : Z ⟶ Y) (f : X ⟶ Y) [IsOpenImmersion i.base.hom] [Etale f.base.hom]
    (h : ∀ y, y ∉ Set.range i.cp → ∃! x, f.cp x = y) :
    IsNisExcision i.base.hom f.base.hom := by
  refine Scheme.Hom.nis_complex _ _ Y.π fun y hy => ?_
  obtain ⟨y,rfl⟩ := Y.exists_cp_val y
  obtain ⟨x, hx, uniq⟩ := h y (by rintro ⟨z,rfl⟩; exact hy ⟨z.val,rfl⟩)
  refine ⟨x.val, congrArg Subtype.val hx, fun z hz => ?_⟩
  obtain ⟨z,rfl⟩ := X.exists_cp_val z
  exact congrArg Subtype.val (uniq z (Subtype.ext hz))

lemma sepX (X : SmFT ℚ) : X.X.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← terminal.comp_from X.π]
  infer_instance

lemma gal_of_cp (p : X ⟶ Y) [IsProper p.base.hom] [Etale p.base.hom]
    {I : Type} (σ : I → (X ⟶ X))
    (surj : Function.Surjective p.cp)
    (over : ∀ i, σ i ≫ p = p)
    (perm : ∀ i, ∃ e : Equiv.Perm I, ∀ j, σ i ≫ σ j = σ (e j))
    (transitive : ∀ x y, p.cp x = p.cp y → ∃! i, (σ i).cp x = y) :
    Gal p σ where
  fin := by
    have : LocallyQuasiFinite p.base.hom := by
      rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
      exact top_unique fun x _ => (p.base.hom.etaleAt x).quasiFiniteAt
    exact IsFinite.of_isProper_of_locallyQuasiFinite _
  etale := inferInstance
  surj := surjective_of_cp _ surj
  over := over
  perm := perm
  transitive := by
    have := X.sepX
    apply Scheme.Hom.gal_complex p.base.hom Y.π (fun i => (σ i).base.hom)
    intro x y e
    obtain ⟨x,rfl⟩ := X.exists_cp_val x
    obtain ⟨y,rfl⟩ := X.exists_cp_val y
    exact (existsUnique_congr fun _ => Subtype.ext_iff).mp (transitive x y (Subtype.ext e))

/-! ## Open and étale maps

Thin wrappers around the corresponding conditions on underlying schemes.
-/

abbrev Imm (f : X ⟶ Y) := IsOpenImmersion f.base.hom
abbrev Ét (f : X ⟶ Y) := Etale f.base.hom
abbrev ÉtAt (f : X ⟶ Y) (x : X.cp) := f.base.hom.EtaleAt x.supp

variable {f : X ⟶ Y} {g : Y ⟶ Z} {x : X.cp}

lemma Imm.trans (hf : Imm f) (hg : Imm g) : Imm (f ≫ g) :=
  inferInstanceAs (IsOpenImmersion (f.base.hom ≫ g.base.hom))

lemma Imm.ét (hf : Imm f) : Ét f := inferInstance

lemma Imm.inj (hf : Imm f) : Function.Injective f.cp := f.inj_cp

lemma Imm.mono (hf : Imm f) : Mono f :=
  ⟨fun _ _ h => cp_ext fun x => hf.inj (comm_cp h x)⟩

lemma Imm.factor (hg : Imm g) (i : X ⟶ Z) (h : ∀ x, i.cp x ∈ Set.range g.cp) :
    ∃ a, a ≫ g = i := by
  have e : Set.range i.base.hom ⊆ Set.range g.base.hom := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := X.cp_surj x
    exact (g.mem_range_cp (i.cp x)).mp (h x)
  exact ⟨⟨⟨_,Subsingleton.elim ..⟩⟩,
    Hom.ext (SFT.Hom.ext (IsOpenImmersion.lift_fac _ _ e))⟩

lemma Ét.trans (hf : Ét f) (hg : Ét g) : Ét (f ≫ g) :=
  inferInstanceAs (Etale (f.base.hom ≫ g.base.hom))

lemma Ét.of_trans (h : Ét (f ≫ g)) (hg : Ét g) : Ét f := by
  have : Etale (f.base.hom ≫ g.base.hom) := h
  exact Etale.of_comp _ g.base.hom

lemma Ét.atCp (hf : Ét f) (x : X.cp) : ÉtAt f x := f.base.hom.etaleAt _

lemma ÉtAt.trans (hf : ÉtAt f x) (hg : ÉtAt g (f.cp x)) : ÉtAt (f ≫ g) x :=
  hf.comp hg

lemma ÉtAt.of_trans (h : ÉtAt (f ≫ g) x) (hg : ÉtAt g (f.cp x)) : ÉtAt f x :=
  Scheme.Hom.EtaleAt.of_comp h hg

/-! ## Zariski opens -/

def ZOpen (p : X.cp → Prop) : Prop :=
  ∃ U : X.X.Opens, ∀ x : X.cp, x.supp ∈ U ↔ p x

namespace ZOpen

variable {p q : X.cp → Prop}

lemma cong (hp : ZOpen p) (h : ∀ x, p x ↔ q x) : ZOpen q :=
  hp.imp fun _ e x => (e x).trans (h x)

lemma and (hp : ZOpen p) (hq : ZOpen q) : ZOpen (fun x => p x ∧ q x) := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  exact ⟨u ⊓ v, fun x => and_congr (hu x) (hv x)⟩

lemma or (hp : ZOpen p) (hq : ZOpen q) : ZOpen (fun x => p x ∨ q x) := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  exact ⟨u ⊔ v, fun x => or_congr (hu x) (hv x)⟩

lemma pre (hp : ZOpen p) (a : Y ⟶ X) : ZOpen (fun y => p (a.cp y)) := by
  obtain ⟨u,hu⟩ := hp
  exact ⟨a.base.hom ⁻¹ᵁ u, fun y => hu (a.cp y)⟩

lemma ne (a b : X ⟶ Y) : ZOpen (fun x => a.cp x ≠ b.cp x) := by
  have := Y.sepX
  let i := equalizer.ι a.base.hom b.base.hom
  exact ⟨⟨_,i.isClosedEmbedding.isClosed_range.isOpen_compl⟩, fun x =>
    not_congr ((Scheme.Hom.eq_pt_iff_support_range ..).symm.trans (by rw [Subtype.ext_iff]; rfl))⟩

lemma étAt (f : X ⟶ Y) : ZOpen (ÉtAt f) :=
  ⟨⟨{x | f.base.hom.EtaleAt x}, isOpen_iff_mem_nhds.mpr (fun _ h =>
    Scheme.Hom.EtaleAt.eventually h)⟩, fun _ => Iff.rfl⟩

end ZOpen

lemma Imm.zOpen (hf : Imm f) : ZOpen (fun y => y ∈ Set.range f.cp) :=
  ⟨f.base.hom.opensRange, fun y => (f.mem_range_cp y).symm⟩

lemma openImm_cp (u : X.X.Opens) (x : X.cp) :
    x ∈ Set.range (X.openImm u).cp ↔ x.supp ∈ u := by
  rw [Hom.mem_range_cp]
  change _ ∈ Set.range u.ι ↔ _
  rw [u.range_ι]
  rfl

lemma ZOpen.chart {p : X.cp → Prop} (h : ZOpen p) :
    ∃ (U : SmFT ℚ) (j : U ⟶ X), Imm j ∧ ∀ x, x ∈ Set.range j.cp ↔ p x := by
  obtain ⟨u,hu⟩ := h
  exact ⟨_, X.openImm u, inferInstance, fun x => (openImm_cp u x).trans (hu x)⟩

private lemma diag_test {A B C : Scheme.{0}} (a b : A ⟶ B) (g : B ⟶ C)
    [C.IsSeparated] [Etale g] :
    ∃ u : A.Opens, ∀ x : A.pt ℂ, x.support ∈ u ↔
      (g.pt (a.pt x) = g.pt (b.pt x) → a.pt x = b.pt x) := by
  let i := equalizer.ι (a ≫ g) (b ≫ g)
  let d := pullback.diagonal g
  let f := pullback.lift (i ≫ a) (i ≫ b) (f := g) (g := g) (by
    rw [Category.assoc, Category.assoc]; exact equalizer.condition ..)
  let V := f ⁻¹ᵁ d.opensRange
  have hv (y : (equalizer (a ≫ g) (b ≫ g)).pt ℂ) : y.support ∈ V ↔ a.pt (i.pt y) = b.pt (i.pt y) := by
    have ha : (pullback.fst g g).pt (f.pt y) = a.pt (i.pt y) := by
      rw [← Scheme.pt.pt_comp, pullback.lift_fst, Scheme.pt.pt_comp]
    have hb : (pullback.snd g g).pt (f.pt y) = b.pt (i.pt y) := by
      rw [← Scheme.pt.pt_comp, pullback.lift_snd, Scheme.pt.pt_comp]
    change (f.pt y).support ∈ Set.range d ↔ _
    rw [← Scheme.pt.mem_range_pt_iff, ← ha, ← hb]
    generalize f.pt y = z
    constructor
    · rintro ⟨_,rfl⟩
      simp [d, ← Scheme.pt.pt_comp]
    · intro h
      refine ⟨(pullback.fst g g).pt z, (IsPullback.of_hasPullback _ _).pt_ext ?_ ?_⟩
      · rw [← Scheme.pt.pt_comp, pullback.diagonal_fst]; simp
      · rw [← Scheme.pt.pt_comp, pullback.diagonal_snd]; simpa
  obtain ⟨u,hu,e⟩ := i.isEmbedding.isInducing.isOpen_iff.mp V.isOpen
  refine ⟨⟨(Set.range i)ᶜ ∪ u, i.isClosedEmbedding.isClosed_range.isOpen_compl.union hu⟩,
    fun x => ?_⟩
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, Scheme.Hom.eq_pt_iff_support_range]
  change (x.support ∉ Set.range i ∨ _) ↔ _
  rw [← imp_iff_not_or]
  refine imp_congr_right fun hx => ?_
  obtain ⟨y,rfl⟩ : x ∈ Set.range i.pt := by rw [i.range_pt_support]; exact hx
  rw [← hv]
  change y.support ∈ i ⁻¹' u ↔ y.support ∈ (V : Set _)
  rw [e]

lemma Ét.zOpen (hg : Ét g) (a b : X ⟶ Y) :
    ZOpen (fun x => g.cp (a.cp x) = g.cp (b.cp x) → a.cp x = b.cp x) := by
  have := Z.sepX
  obtain ⟨u,hu⟩ := diag_test a.base.hom b.base.hom g.base.hom
  refine ⟨u, fun x => (hu x.val).trans ?_⟩
  change _ ↔ (_ → _)
  rw [Subtype.ext_iff (a1 := g.cp _), Subtype.ext_iff (a1 := a.cp _)]
  rfl

/-! ## Fiber products -/

abbrev CPB (a : B ⟶ X) (b : B ⟶ Y) (i : X ⟶ Z) (j : Y ⟶ Z) : Prop :=
  IsPullback a.base.hom b.base.hom i.base.hom j.base.hom

namespace CPB

variable {a : B ⟶ X} {b : B ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
  (h : CPB a b i j)

include h

lemma sym : CPB b a j i := h.flip

lemma eqn : a ≫ i = b ≫ j := pb_comm h

lemma eq_cp (z : B.cp) : i.cp (a.cp z) = j.cp (b.cp z) := comm_cp h.eqn z

lemma jointly {x y : B.cp} (ha : a.cp x = a.cp y) (hb : b.cp x = b.cp y) :
    x = y :=
  Subtype.ext (h.pt_ext (congrArg Subtype.val ha) (congrArg Subtype.val hb))

lemma exists_cp {x : X.cp} {y : Y.cp} (w : i.cp x = j.cp y) :
    ∃ z, a.cp z = x ∧ b.cp z = y :=
  have e : i.base.hom.pt x.val = j.base.hom.pt y.val := congrArg Subtype.val w
  ⟨⟨h.ptLift _ _ e, Subsingleton.elim ..⟩,
   Subtype.ext (h.ptLift_fst _ _ e), Subtype.ext (h.ptLift_snd _ _ e)⟩

lemma mem_range (x : X.cp) :
    x ∈ Set.range a.cp ↔ i.cp x ∈ Set.range j.cp := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,(h.eq_cp z).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz,-⟩ := h.exists_cp hy.symm
    exact ⟨z,hz⟩

lemma factor {A : SmFT ℚ} (u : A ⟶ X) (v : A ⟶ Y) (e : u ≫ i = v ≫ j) :
    ∃ t, t ≫ a = u ∧ t ≫ b = v :=
  ⟨⟨⟨h.lift _ _ (congrArg SFT.Hom.hom (congrArg Hom.base e)), Subsingleton.elim ..⟩⟩,
   Hom.ext (SFT.Hom.ext (h.lift_fst ..)), Hom.ext (SFT.Hom.ext (h.lift_snd ..))⟩

lemma ét (hj : Ét j) : Ét a := MorphismProperty.of_isPullback (P := @Etale) h.sym hj

lemma imm (hj : Imm j) : Imm a :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.sym hj

end CPB

lemma Ét.square (hg : Ét g) (i : X ⟶ Z) :
    ∃ (P : SmFT ℚ) (a : P ⟶ X) (b : P ⟶ Y), CPB a b i g := by
  have e := SFT.pullback_hom i.base g.base
  let a := pullback.fst i.base g.base
  have : Etale a.hom := MorphismProperty.of_isPullback (P := @Etale) e.flip hg
  have : Smooth (pullback i.base g.base).π := by rw [← a.over]; infer_instance
  exact ⟨⟨pullback i.base g.base⟩, ⟨a⟩, ⟨pullback.snd _ _⟩, e⟩

lemma Imm.cpb {u : B ⟶ Y} {v : X ⟶ Z} {a : B ⟶ X} {b : Y ⟶ Z}
    (hu : Imm u) (hv : Imm v) (w : a ≫ v = u ≫ b)
    (h : ∀ y : Y.cp, y ∈ Set.range u.cp ↔ b.cp y ∈ Set.range v.cp) :
    CPB a u v b := by
  refine IsOpenImmersion.isPullback _ _ _ _
    (congrArg SFT.Hom.hom (congrArg Hom.base w.symm)) ?_
  ext y
  obtain ⟨y,rfl⟩ := Y.cp_surj y
  specialize h y
  rw [Hom.mem_range_cp, Hom.mem_range_cp] at h
  exact h.symm

/-! ## Products -/

lemma cpb_prod_left (f : X ⟶ Y) (Z : SmFT ℚ) :
    CPB (prodMap f (𝟙 Z)) (fst ..) (fst ..) f := SFT.isPullback_prodMap_id ..

lemma cpb_prod_right (X : SmFT ℚ) (f : Y ⟶ Z) :
    CPB (prodMap (𝟙 X) f) (snd ..) (snd ..) f := SFT.isPullback_id_prodMap ..

def cpPair (x : X.cp) (y : Y.cp) : (X.prod Y).cp := SFT.pairPt x y

lemma prod_cp_ext {x y : (X.prod Y).cp}
    (h : (fst ..).cp x = (fst ..).cp y)
    (k : (snd ..).cp x = (snd ..).cp y) : x = y :=
  SFT.prod_pt_ext h k

@[simp] lemma fst_cpPair (x : X.cp) (y : Y.cp) : (fst ..).cp (cpPair x y) = x :=
  SFT.fst_pairPt ..

@[simp] lemma snd_cpPair (x : X.cp) (y : Y.cp) : (snd ..).cp (cpPair x y) = y :=
  SFT.snd_pairPt ..

lemma cpPair_inj {x x' : X.cp} {y y' : Y.cp} :
    cpPair x y = cpPair x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨by simpa using congrArg (fst ..).cp h,
    by simpa using congrArg (snd ..).cp h⟩, by rintro ⟨rfl,rfl⟩; rfl⟩

@[simp] lemma cp_pair (a : X ⟶ Y) (b : X ⟶ Z) (x : X.cp) :
    (pair a b).cp x = cpPair (a.cp x) (b.cp x) := SFT.pair_pt ..

@[simp] lemma cp_prodMap (a : X ⟶ Y) (b : Z ⟶ B) (x : (X.prod Z).cp) :
    (prodMap a b).cp x = cpPair (a.cp ((fst ..).cp x)) (b.cp ((snd ..).cp x)) := by
  apply prod_cp_ext <;> simp [comm_cp (prodMap_fst ..), comm_cp (prodMap_snd ..)]

end OAI.NumberTheory.Transcendence.SmFT
