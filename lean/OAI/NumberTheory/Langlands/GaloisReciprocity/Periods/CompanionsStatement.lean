module

public import OAI.NumberTheory.Langlands.Period.Factor.Statement
public import OAI.NumberTheory.Langlands.WD.WDEulerDefs
public import OAI.NumberTheory.Langlands.WD.Fss
import OAI.NumberTheory.Langlands.PeriodBaseChange
import OAI.NumberTheory.Langlands.DMaps
import OAI.NumberTheory.Langlands.PeriodFiber
import OAI.NumberTheory.Langlands.PeriodFrame
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Flat.Basic

/-!
# Full dimension, crystalline Frobenius, semisimplicity

For use in companions and families:

* `Results`: statement.
* `Reads`: statement that the charpoly on a fiber of Dcris is a given polynomial.
  For a crystalline representation (span condition), crystalline periods equal
  semistable periods; hence a polynomial reading on the latter suffices.
* Also record full total rank of Dcris, and descent of the latter property and
  of semisimplicity of φ on Dst, to coefficient models.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Periods

noncomputable section

open scoped TensorProduct
open Function Module

/-! ### Reading crystalline Frobenius -/

section

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {E : Type} [Field E] [Algebra ℚ_[p] E]
    [PeriodRings] [PeriodRingFacts]
    (i : G →* Gp p) (X : FRep E G)
    (τ : fixedUnram i →ₐ[ℚ_[p]] E)

/-- τ-eigenspace in crystalline periods. -/
def fiber : Submodule E (PT ℚ_[p] E X (BCris p)) :=
  X.DCris i ⊓ PT.fiber _ _ _ (BCris.base i) τ

/-- Characteristic polynomial of φ^(-f) at τ, when periods have full dimension. -/
def Reads (P : Polynomial E) : Prop :=
  finrank E (fiber i X τ) = X.dim ∧
    ∃ (_ : FiniteDimensional E (fiber i X τ)) (T : End E (fiber i X τ)),
      (∀ x, (PT.crisPhi _ _ _ ^ finrank ℚ_[p] (fixedUnram i)) (T x).val = x.val) ∧
        Bijective T ∧ T.charpoly = P

/-- Crystalline periods decompose as sum of components. -/
theorem decomposition [IsAlgClosed E] (hi : IsOpen (Set.range i)) :
    ∃ (_ : Fintype (fixedUnram i →ₐ[ℚ_[p]] E))
      (e : ((τ : fixedUnram i →ₐ[ℚ_[p]] E) → fiber i X τ) ≃ₗ[E] X.DCris i),
      ∀ x, (e x).val = ∑ τ, (x τ).val :=
  have := fixedUnram.finite hi
  have r := BCris.regular hi
  ⟨inferInstance, (PT.equivFiberPi (BCris.base i)
    (fun a _ => r.rmul_mem_periods X (r.fixed a))).symm, fun _ => rfl⟩

def stFiber : Submodule E (PT ℚ_[p] E X (BSt p)) :=
  X.DSt i ⊓ PT.fiber _ _ _ (BSt.base i) τ

def StReads (P : Polynomial E) : Prop :=
  finrank E (stFiber i X τ) = X.dim ∧
    ∃ (_ : FiniteDimensional E (stFiber i X τ)) (T : End E (stFiber i X τ)),
      (∀ x, (PT.stPhi _ _ _ ^ finrank ℚ_[p] (fixedUnram i)) (T x).val = x.val) ∧ T.charpoly = P

theorem st_of_cris (h : X.CrisAdmissible i) : X.StAdmissible i :=
  FRep.Admissible.map_period h (IsScalarTower.toAlgHom ..)
    (fun g a => (BSt.smul_cris (i g) a).symm)

private theorem transfer_mem (x : PT ℚ_[p] E X (BCris p)) :
    PT.crisToSt p E X x ∈ stFiber i X τ ↔ x ∈ fiber i X τ :=
  and_congr (X.crisToSt_mem_iff _ _) (forall_congr' fun a => by
    rw [← map_smul,
      show PT.rmul _ _ _ (BSt.base i a) (PT.crisToSt p E X x) =
        PT.crisToSt p E X (PT.rmul _ _ _ (BCris.base i a) x) from
          (PT.map_rmul LinearMap.id (IsScalarTower.toAlgHom ..) _ _).symm]
    exact (PT.crisToSt_injective ..).eq_iff)

variable [Infinite E] {i X} (hi : IsOpen (Set.range i)) (hx : X.CrisAdmissible i)

include hi hx

theorem cris_full : finrank E (X.DCris i) = finrank ℚ_[p] (fixedUnram i) * X.dim := by
  have := fixedUnram.finite hi
  exact (FRep.Admissible.comparison hx (BCris.regular hi)).dimension.2

private theorem transfer :
    ∃ e : fiber i X τ ≃ₗ[E] stFiber i X τ,
      ∀ x : fiber i X τ, PT.crisToSt p E X x.val = (e x).val := by
  have := fixedUnram.finite hi
  obtain ⟨hst, dim⟩ := (FRep.Admissible.comparison (st_of_cris _ _ hx) (BSt.regular hi)).dimension
  have := X.finiteDCris hi
  have surj : Surjective (X.DCrisToSt i) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((cris_full hi hx).trans dim.symm)).mp (X.DCrisToSt_injective i)
  let t : fiber i X τ →ₗ[E] stFiber i X τ :=
    (PT.crisToSt ..).restrict fun _ => (transfer_mem ..).mpr
  refine ⟨LinearEquiv.ofBijective t ⟨fun _ _ h => Subtype.ext ?_, ?_⟩, fun _ => rfl⟩
  · exact PT.crisToSt_injective p E X (congrArg Subtype.val h)
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx'⟩ := surj ⟨y, hy.1⟩
    have e : PT.crisToSt p E X x.val = y := congrArg Subtype.val hx'
    subst y
    exact ⟨⟨x, (transfer_mem ..).mp hy⟩, rfl⟩

variable {τ}

/-- Read the polynomial on crystalline periods by reading on semistable periods. -/
theorem of_stReads {P : Polynomial E} (h : StReads i X τ P) : Reads i X τ P := by
  obtain ⟨hd, hf, T, hT, hP⟩ := h
  obtain ⟨e, he⟩ := transfer τ hi hx
  have := FiniteDimensional.of_injective e.toLinearMap e.injective
  let U := e.symm.conj T
  suffices inv : ∀ x, (PT.crisPhi _ _ _ ^ finrank ℚ_[p] (fixedUnram i)) (U x).val = x.val by
    have inj : Injective U := by
      intro x y eq
      apply Subtype.ext
      rw [← inv, ← inv y, eq]
    exact ⟨e.finrank_eq.trans hd, this, U, inv,
      ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩, (e.symm.charpoly_conj T).trans hP⟩
  intro x
  rw [show U x = e.symm (T (e x)) from rfl]
  have hs : Semiconj (PT.crisToSt p E X) (PT.crisPhi ..) (PT.stPhi ..) :=
    fun _ => (PT.stPhi_crisToSt _).symm
  apply PT.crisToSt_injective
  rw [End.pow_apply, hs.iterate_right, he, he, LinearEquiv.apply_symm_apply, ← End.pow_apply, hT]

end

/-! ### Coefficient models -/

section

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {E L : Type} [Field E] [Field L]
    [Algebra E L]

open Polynomial in
private theorem descend {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (φ : End E V) (hs : End.IsSemisimple (φ.baseChange L)) : φ.IsSemisimple := by
  -- The annihilator stays radical by contraction.
  let i := End.baseChangeHom E L V
  have hi : Injective i := LinearMap.baseChangeHom_injective E V L
  have eq : RingHom.ker (aeval (R := E) φ) =
      (RingHom.ker (aeval (R := L) (i φ))).comap (mapRingHom (algebraMap E L)) := by
    ext P
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, coe_mapRingHom,
      aeval_map_algebraMap, aeval_algHom_apply, map_eq_zero_iff i hi]
  apply End.isSemisimple_of_squarefree_aeval_eq_zero _ (minpoly.aeval E φ)
  apply IsRadical.squarefree (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))
  rw [isRadical_iff_span_singleton, Ideal.span, ← minpoly.ker_aeval_eq_span_minpoly, eq]
  apply Ideal.IsRadical.comap
  rw [← AEval.annihilator_eq_ker_aeval (M := L ⊗[E] V)]
  exact hs.annihilator_isRadical

variable [PeriodRings] [PeriodRingFacts]
    [Algebra ℚ_[p] E] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] E L]
    (i : G →* Gp p) {X : FRep L G}

private theorem base_phi (Y : FRep E G) (x : L ⊗[E] Y.DSt i) :
    Y.baseChangePeriods L (BSt.rep i) ((Y.DStPhi i).baseChange L x) =
      (Y.baseChange L).DStPhi i (Y.baseChangePeriods L (BSt.rep i) x) := by
  let j := (Y.DSt i).subtype
  have compat : j ∘ₗ Y.DStPhi i = PT.stPhi _ _ _ ∘ₗ j := rfl
  apply Subtype.ext
  change PT.baseChange L (j.baseChange L ((Y.DStPhi i).baseChange L x)) =
    PT.map LinearMap.id (BSt.phi p).toLinearMap (PT.baseChange L (j.baseChange L x))
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, compat,
    LinearMap.baseChange_comp, LinearMap.comp_apply, PT.map_right_baseChange]
  rfl

private def base (Y : FRep E G) (e : (Y.baseChange L).Equiv X)
    {B : Type} [AddCommGroup B] [Module ℚ_[p] B] (σ : Representation ℚ_[p] G B) :
    L ⊗[E] Y.periods σ ≃ₗ[L] X.periods σ :=
  Y.baseChangePeriods L σ ≪≫ₗ
    LinearEquiv.ofBijective (FRep.periodsMap σ e.toIntertwiningMap)
      (FRep.periodsMap_bijective σ _ e.toLinearEquiv.bijective)

/-- Descend semisimplicity of φ on Dst to any coefficient model. -/
theorem semisimple_descend (hi : IsOpen (Set.range i)) (hs : (X.DStPhi i).IsSemisimple)
    (Y : FRep E G) (h : (Y.baseChange L).Iso X) :
    (Y.DStPhi i).IsSemisimple := by
  obtain ⟨e⟩ := h
  have := Y.finiteDSt hi
  refine descend (L := L) _ ((LinearEquiv.isSemisimple_iff _ _
    (base Y e (BSt.rep i)) ?_).mpr hs)
  refine LinearMap.ext fun x => ?_
  change FRep.periodsMap _ _ (Y.baseChangePeriods _ _ _) = _
  rw [base_phi]
  exact FRep.DStMap_phi _ _ _

omit [PeriodRingFacts] in
/-- Descend full total dimension of Dcris to any coefficient model. -/
theorem full_descend (hs : finrank L (X.DCris i) = finrank ℚ_[p] (fixedUnram i) * X.dim)
    (Y : FRep E G) (h : (Y.baseChange L).Iso X) :
    finrank E (Y.DCris i) = finrank ℚ_[p] (fixedUnram i) * Y.dim := by
  obtain ⟨e⟩ := h
  have dim : finrank L (L ⊗[E] Y) = X.dim := e.toLinearEquiv.finrank_eq
  have per := (base Y e (BCris.rep i)).finrank_eq
  rw [finrank_baseChange] at per dim
  rw [per, hs, ← dim]
  rfl

end

/-! ### Statements -/

section

variable {p : ℕ} [Fact p.Prime] [PeriodRings] [PeriodRingFacts]
    {G : Type} [Group G] (i : G →* Gp p) (X : FRep (QpBar p) G)

def Full {E : Type} [Field E] [Algebra ℚ_[p] E] (Y : FRep E G) : Prop :=
  finrank E (Y.DCris i) = finrank ℚ_[p] (fixedUnram i) * Y.dim

/-- Full total dimension, also on any coefficient model. -/
def Crystalline : Prop :=
  Full i X ∧
    ∀ {E : Type} [Field E] [Algebra ℚ_[p] E] [Algebra E (QpBar p)]
      [IsScalarTower ℚ_[p] E (QpBar p)] (Y : FRep E G), (Y.baseChange (QpBar p)).Iso X → Full i Y

/-- Semisimple φ on Dst as linear operator over coefficients, also on any coefficient model. -/
def FrobSS : Prop :=
  (X.DStPhi i).IsSemisimple ∧
    ∀ {E : Type} [Field E] [Algebra ℚ_[p] E] [Algebra E (QpBar p)]
      [IsScalarTower ℚ_[p] E (QpBar p)] (Y : FRep E G),
        (Y.baseChange (QpBar p)).Iso X → (Y.DStPhi i).IsSemisimple

theorem crystalline (hi : IsOpen (Set.range i)) (hx : X.CrisAdmissible i) :
    Crystalline i X :=
  have h := cris_full hi hx
  ⟨h, fun Y => full_descend _ h Y⟩

end

variable {p : ℕ} [Fact p.Prime] [PeriodRings] [PeriodRingFacts] [LocalWDData]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (h : (resChar K).val = p) (X : FRep (QpBar p) (AbsGal K))

abbrev res (H : OpenSubgroup (AbsGal K)) := X.comp H.toSubgroup.subtype

open Period.Factor (gal)
open WeilDegree (deg)

structure Conclusions : Prop where
  /-- For all finite extensions: the local Galois map has open range. -/
  allowed (H) : IsOpen (Set.range (gal h H))
  /-- Crystalline (full total dimension) and reading of Frobenius polynomial. -/
  good : X.localWD.Unramified →
    Crystalline (gal h ⊤) (res X ⊤) ∧
      ∀ w, deg w = 1 → ∀ τ, Reads (gal h ⊤) (res X ⊤) τ (X.localWD.r.charpoly w)
  /-- Semisimplicity on periods, over every finite extension. -/
  semisimple : X.localWD.Fss → ∀ H, FrobSS (gal h H) (res X H)

def Results : Prop :=
  ∀ {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (h : (resChar K).val = p) (X : FRep (QpBar p) (AbsGal K)),
    X.LocalGeometric → Conclusions h X

end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Periods
