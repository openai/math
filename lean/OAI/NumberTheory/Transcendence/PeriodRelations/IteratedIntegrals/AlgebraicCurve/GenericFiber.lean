module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.AlgebraicCurve.Order
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.SeparableDegree

/-!
# Geometric generic fibers

Also complex points in a common Galois orbit iff same support.
See too Two/DA/GeomPoints for generic complex points.

Here we work with function fields directly on both curves, and
recover the degree on a generic analytic fiber.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.AlgebraicCurve

open Curve
open AlgebraicGeometry CategoryTheory

variable {X Y : Curve}

open Scheme.pt

/-! ## Embeddings -/

section
open Cardinal

private lemma trdeg_ess (K : Type) [Field K] [Algebra qbar K]
    [Algebra.EssFiniteType qbar K] : Algebra.trdeg qbar K < ℵ₀ := by
  let A := Algebra.EssFiniteType.subalgebra qbar K
  have : Algebra.IsAlgebraic A K :=
    IsLocalization.isAlgebraic K (Algebra.EssFiniteType.submonoid qbar K)
  rw [← trdeg_add_eq qbar A, trdeg_eq_zero (R := A), add_zero]
  exact trdeg_lt_aleph0_of_finiteType

private lemma trdeg_complex : ℵ₀ < Algebra.trdeg qbar ℂ := by
  obtain ⟨_,ht⟩ := exists_isTranscendenceBasis qbar ℂ
  have h : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have hq : #↥qbar ≤ ℵ₀ := by
    simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ qbar
  rw [← ht.cardinalMk_eq_trdeg,
    ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hq h]
  exact h

lemma exists_embedding (X : Curve) : Nonempty (X.Fr →ₐ[qbar] ℂ) := by
  have : Algebra.EssFiniteType qbar X.Fr :=
    (X.X.π.fpAt (genericPoint X.X.X)).essFiniteType_affine
  exact Fields.algHom_trdeg (by simpa only [lift_id] using ((trdeg_ess X.Fr).trans trdeg_complex).le)

private lemma homogeneous {F K L : Type} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [IsAlgClosed L] (hK : Algebra.trdeg F K < ℵ₀)
    (i j : K →ₐ[F] L) :
    ∃ σ : L ≃ₐ[F] L, ∀ t, σ (i t) = j t := by
  let e := i.equivFieldRange
  obtain ⟨σ,h⟩ := Fields.exists_extend (j.comp e.symm.toAlgHom)
    (.inl (e.trdeg_eq ▸ hK))
  exact ⟨σ,fun t => (h (e t)).trans (congrArg j (e.symm_apply_apply t))⟩

/-- Same support implies same complex Galois orbit. -/
lemma conjugacy {Z : SchFT qbar} (x y : Z.pt MixedTate.qfiber)
    (h : x.val.support = y.val.support) :
    ∃ σ : ℂ ≃ₐ[qbar] ℂ, x.val.map σ.toAlgHom.toRingHom = y.val := by
  let b := y.val.support
  let s := Z.X.ptRes b
  let := (Z.π.pt s).toRingHom.toAlgebra
  have : Algebra.EssFiniteType qbar (Z.X.residueField b) := (Z.π.fpAt b).essFiniteType_res
  have aux (z : Z.pt MixedTate.qfiber) (hz : z.val.support = b) :
      ∃ i : Z.X.residueField b →ₐ[qbar] ℂ, s.map i.toRingHom = z.val := by
    have : ∃ i : Z.X.residueField z.val.support →+* ℂ,
        (Z.X.ptRes z.val.support).map i = z.val := ⟨_, ptRes_map_evalRes z.val⟩
    rw [hz] at this
    obtain ⟨i,hi⟩ := this
    refine ⟨⟨i, ?_⟩,hi⟩
    have hq : Z.π.pt (s.map i) = MixedTate.qfiber := (congrArg Z.π.pt hi).trans z.property
    rw [pt_map] at hq
    have := congrArg (·.toRingHom) hq
    rw [Sp.toRingHom_map, MixedTate.qfiber, Sp.toRingHom_pt] at this
    exact DFunLike.congr_fun this
  obtain ⟨i,hi⟩ := aux x h
  obtain ⟨j,hj⟩ := aux y rfl
  obtain ⟨σ,hσ⟩ := homogeneous (trdeg_ess _) i j
  have eq : σ.toAlgHom.toRingHom.comp i.toRingHom = j.toRingHom := RingHom.ext hσ
  exact ⟨σ,by rw [← hi, map_map, eq, hj]⟩

end

private lemma dimension_by_embeddings {F E : Type} [Field F] [Field E]
    [Algebra F E] [Algebra F ℂ] [Finite (E →ₐ[F] ℂ)] (e : E →ₐ[F] ℂ) :
    Module.finrank F E = Nat.card (E →ₐ[F] ℂ) := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have : Algebra.IsAlgebraic F E := by
    constructor
    intro x
    obtain ⟨p,hp,h⟩ : IsAlgebraic F (e x) :=
      Fields.isAlgebraic_of_countable_orbit _ <|
        (Set.countable_range (fun f : E →ₐ[F] ℂ => f x)).mono (by
          rintro _ ⟨σ,rfl⟩
          exact ⟨σ.toAlgHom.comp e,rfl⟩)
    exact ⟨p,hp,e.injective (show e _ = e _ by rw [← Polynomial.aeval_algHom_apply, h, map_zero])⟩
  have := (algebraMap F ℂ).charZero
  rw [← Field.finSepDegree_eq_of_isAlgClosed, Field.finSepDegree_eq_finrank_of_isSeparable]

/-! ## Generic fibers -/

lemma coheight_zero (X : Curve) (b : X.X.X) :
    Order.coheight b = 0 ↔ b = genericPoint X.X.X := by
  rw [Order.coheight_eq_zero]
  have top (z : X.X.X) : z ≤ genericPoint X.X.X :=
    (genericPoint_spec _).specializes trivial
  constructor
  · intro h
    exact (Specializes.antisymm (x := b) (h (top b)) (top b)).eq
  · rintro rfl z _
    exact top z

def Generic (x : X.C) : Prop := x.val.support = genericPoint X.X.X

lemma exists_generic (X : Curve) : ∃ x : X.C, Generic x := by
  obtain ⟨i⟩ := exists_embedding X
  have eq : X.X.π.pt (X.etaPt.map i.toRingHom) = MixedTate.qfiber := by
    rw [pt_map]
    change X.etaBase.map _ = Sp.pt _
    rw [← Sp.pt_toRingHom (X.etaBase.map _),Sp.toRingHom_map]
    exact congrArg Sp.pt (RingHom.ext i.commutes)
  refine ⟨⟨_,eq⟩,?_⟩
  change (X.etaPt.map _).support = _
  rw [support_map, eta_support]

lemma Generic.not_base {x : X.C} (h : Generic x) (y : X.P) :
    x.val.support ≠ base y := by
  intro eq
  have zero := (coheight_zero ..).mpr h
  rw [eq, coheight_base] at zero
  simp at zero

lemma Generic.above {p : X.X ⟶ Y.X} {x : X.C} {y : Y.C}
    (hy : Generic y) (hx : p.pt x = y) : Generic x := by
  apply (coheight_zero ..).mp
  by_contra nz
  have one : Order.coheight x.val.support = 1 :=
    le_antisymm (by
      have e := X.X.π.rdim_eq x.val.support
      rw [X.good.dim,Nat.cast_one] at e
      rw [e]; exact le_add_self) (Order.one_le_iff_ne_zero.mpr nz)
  obtain ⟨z,hz⟩ := SFT.exists_ratPt ((closed_iff ..).mpr one)
  apply hy.not_base (p.pt z)
  rw [← hx]
  change (p.hom.pt _).support = (p.hom.pt _).support
  rw [support_pt, support_pt, hz]

lemma Generic.cardinality [RiemannRoch] {p : X.X ⟶ Y.X}
    (hp : Nonconstant p) {y : Y.C} (hy : Generic y) :
    Nat.card (p.pt ⁻¹' {y}) = Curve.degree p.pt := by
  rw [Nat.card_coe_set_eq, hp.branched.ncard_eq_degree]
  intro x hx
  by_contra ne
  obtain ⟨z,rfl⟩ := algebraic_ram hp x ne
  exact (hy.above hx).not_base z (by
    change (z.val.map _).support = _
    rw [support_map]; rfl)

section
variable [Algebra Y.Fr X.Fr] [Algebra Y.Fr ℂ] {p : X.X ⟶ Y.X}

lemma Pull.equivalence (hi : Pull p (algebraMap Y.Fr X.Fr))
    {y : Y.C} (hy : y.val = Y.etaPt.map (algebraMap Y.Fr ℂ)) :
    ∃ e : (X.Fr →ₐ[Y.Fr] ℂ) ≃ (p.pt ⁻¹' {y}),
      ∀ i, (e i).val.val = X.etaPt.map i.toRingHom := by
  have gen : Generic y := by rw [Generic,hy,support_map,eta_support]
  have criterion (i : X.Fr →+* ℂ) :
      p.hom.pt (X.etaPt.map i) = y.val ↔
        i.comp (algebraMap Y.Fr X.Fr) = algebraMap Y.Fr ℂ := by
    rw [pt_map,hi,map_map,hy]
    exact etaPt_map_injective.eq_iff
  have make (i : X.Fr →ₐ[Y.Fr] ℂ) :
      ∃ x : p.pt ⁻¹' {y}, x.val.val = X.etaPt.map i.toRingHom := by
    have h := (criterion _).mpr (RingHom.ext i.commutes)
    exact ⟨⟨⟨X.etaPt.map i.toRingHom,by rw [← p.over,pt_comp,h,y.property]⟩,Subtype.ext h⟩,rfl⟩
  choose E he using make
  refine ⟨Equiv.ofBijective E ⟨?_,?_⟩,he⟩
  · intro i j hij
    have e : i.toRingHom = j.toRingHom := etaPt_map_injective (by dsimp only; rw [← he,← he,hij])
    have h := DFunLike.congr_fun e
    exact AlgHom.ext h
  · rintro ⟨x,hx : p.pt _ = _⟩
    obtain ⟨i,hi⟩ := eq_etaPt_map x.val (gen.above hx)
    refine ⟨⟨i,?_⟩,Subtype.ext (Subtype.ext ((he _).trans hi.symm))⟩
    exact DFunLike.congr_fun ((criterion i).mp (hi ▸ congrArg Subtype.val hx))

end

section
variable [RiemannRoch] [Algebra Y.Fr X.Fr] {p : X.X ⟶ Y.X}

lemma Pull.finrank (hi : Pull p (algebraMap Y.Fr X.Fr))
    (hp : Nonconstant p) : Module.finrank Y.Fr X.Fr = Curve.degree p.pt := by
  obtain ⟨y,hy⟩ := exists_generic Y
  obtain ⟨i,e⟩ := eq_etaPt_map y.val hy
  let := i.toAlgebra
  obtain ⟨m,_⟩ := hi.equivalence e
  have cardinal := (Nat.card_congr m).trans (hy.cardinality hp)
  obtain ⟨hne,hfin⟩ := Nat.card_pos_iff.mp (cardinal ▸ hp.branched.degree_pos :
    0 < Nat.card (X.Fr →ₐ[Y.Fr] ℂ))
  exact (dimension_by_embeddings hne.some).trans cardinal

lemma Pull.finite_dimensional (hi : Pull p (algebraMap Y.Fr X.Fr))
    (hp : Nonconstant p) : FiniteDimensional Y.Fr X.Fr :=
  FiniteDimensional.of_finrank_pos (by rw [hi.finrank hp]; exact hp.branched.degree_pos)
end

/-! ## Full Galois action -/

private lemma full_complex (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra K ℂ] [FiniteDimensional K L] :
    FullOver (K := K) (L := L) ↔
      ∀ σ : Equiv.Perm (L →ₐ[K] ℂ), ∃ g : ℂ ≃ₐ[K] ℂ, ∀ i, g.toAlgHom.comp i = σ i := by
  let t : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  have bij : Function.Bijective (fun i : L →ₐ[K] AlgebraicClosure K => t.comp i) :=
    (Nat.bijective_iff_injective_and_card _).mpr ⟨
      fun _ _ h => AlgHom.ext fun x => t.injective (DFunLike.congr_fun h x),
      (Field.finSepDegree_eq_of_isAlgClosed K L (AlgebraicClosure K)).symm.trans
        (Field.finSepDegree_eq_of_isAlgClosed K L ℂ)⟩
  let e := Equiv.ofBijective _ bij
  constructor
  · intro h σ
    obtain ⟨g,hg⟩ := h ((e.trans σ).trans e.symm)
    obtain ⟨f,hf⟩ := homogeneous (by rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos)
      t (t.comp g.toAlgHom)
    refine ⟨f,fun j => ?_⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    have eq : e (g.toAlgHom.comp i) = σ (e i) := by rw [hg]; simp
    rw [← eq]
    exact AlgHom.ext fun x => hf (i x)
  · intro h σ
    obtain ⟨f,hf⟩ := h ((e.symm.trans σ).trans e)
    let := t.toRingHom.toAlgebra
    have : IsScalarTower K (AlgebraicClosure K) ℂ :=
      .of_algebraMap_eq (fun x => (t.commutes x).symm)
    refine ⟨f.restrictNormal (AlgebraicClosure K), fun i => e.injective ?_⟩
    have eq : f.toAlgHom.comp (e i) = e (σ i) := by rw [hf]; simp
    rw [← eq]
    exact AlgHom.ext fun x => f.restrictNormal_commutes (AlgebraicClosure K) (i x)

/-- Galois criterion at one fiber. -/
def Conjugate {p : X.X ⟶ Y.X} {y : Y.C} (σ : Equiv.Perm (p.pt ⁻¹' {y})) : Prop :=
  ∃ g : ℂ ≃+* ℂ, y.val.map g.toRingHom = y.val ∧
    ∀ x, x.val.val.map g.toRingHom = (σ x).val.val

private lemma full_conjugate [RiemannRoch] [Algebra Y.Fr X.Fr] [Algebra Y.Fr ℂ]
    {p : X.X ⟶ Y.X} (hp : Nonconstant p)
    (hi : Pull p (algebraMap Y.Fr X.Fr))
    {y : Y.C} (hy : y.val = Y.etaPt.map (algebraMap Y.Fr ℂ)) :
    FullOver (K := Y.Fr) (L := X.Fr) ↔ ∀ σ, Conjugate (p := p) (y := y) σ := by
  obtain ⟨e,he⟩ := hi.equivalence hy
  have := hi.finite_dimensional hp
  rw [full_complex]
  constructor
  · intro h σ
    obtain ⟨g,hg⟩ := h ((e.trans σ).trans e.symm)
    refine ⟨g.toRingEquiv,?_,?_⟩
    · rw [hy,map_map]
      exact congrArg Y.etaPt.map (RingHom.ext g.commutes)
    · intro x
      obtain ⟨i,rfl⟩ := e.surjective x
      have eq : e (g.toAlgHom.comp i) = σ (e i) := by rw [hg]; simp
      rw [← eq,he,he,map_map]; rfl
  · intro h σ
    obtain ⟨g,gy,gx⟩ := h ((e.symm.trans σ).trans e)
    rw [hy,map_map] at gy
    refine ⟨{ g with commutes' := DFunLike.congr_fun (etaPt_map_injective gy) },fun i => ?_⟩
    have x := gx (e i)
    rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply,he,he,map_map] at x
    have r := DFunLike.congr_fun (etaPt_map_injective x)
    exact AlgHom.ext r

lemma symmetric_iff_conjugate [RiemannRoch] {p : X.X ⟶ Y.X} (hp : Nonconstant p)
    {ι} (hi : Pull p ι) {y : Y.C} (hy : Generic y) :
    Symmetric ι ↔ ∀ σ, Conjugate (p := p) (y := y) σ := by
  obtain ⟨i,h⟩ := eq_etaPt_map y.val hy
  let := ι.toAlgebra
  let := i.toAlgebra
  exact full_conjugate hp hi h

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.AlgebraicCurve
