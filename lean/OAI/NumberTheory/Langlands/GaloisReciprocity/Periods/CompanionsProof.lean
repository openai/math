module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Periods.CompanionsStatement
public import OAI.NumberTheory.Langlands.CrisAPI
import OAI.NumberTheory.Langlands.Period.Factor.Operators
import OAI.ArithmeticGeometry.Langlands.PeriodInertia
import OAI.NumberTheory.Langlands.PeriodFiber
import OAI.NumberTheory.Langlands.InertiaIndex
import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective
import OAI.NumberTheory.Langlands.ZHat.ModIndex
import OAI.NumberTheory.Langlands.WD.FssBasic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.FieldTheory.Galois.Infinite

/-!
# From local WD to period properties

Apply comparison from `Period.Factor`. On Dst for any finite extension (represented by
an open subgroup), all factor maps from Dst to WD together detect every vector.
For a Weil element over that extension of negative degree, descent is trivial, so
these maps intertwine a positive power of φ with a Weil operator. This suffices for
the semisimplicity assertion.

For crystallinity we use explicitly the WD-unramified criterion for crystalline
admissibility from `Geo.LocalWD`; then comparison directly in the base field.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Periods

open Analysis.Langlands ArithmeticGeometry.Langlands

noncomputable section

open Function Module

open Period Factor WeilDegree

variable {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (h : (resChar K).val = p)

open IntermediateField in
private theorem unram_degree :
    finrank ℚ_[p] (Factor.base h ⊤) = absResDegree K := by
  let j := pClosure K p h
  let d := (AbsGal.degree ℚ_[p]).toMonoidHom
  have hc := (isometry_pClosure K p h).continuous
  have hr : (gal h ⊤).range = j.range := by
    ext x
    exact ⟨fun ⟨y, e⟩ => ⟨y, e⟩, fun ⟨y, e⟩ => ⟨⟨y, trivial⟩, e⟩⟩
  -- fixed field intersect maximal unramified = fixed field of the join.
  have e : Factor.base h ⊤ = fixedField (j.range ⊔ d.ker) := by
    rw [Factor.base, fixedUnram, fixedBase, periodUnram.eq_maxUnram, maxUnram, hr]
    refine eq_of_forall_le_iff fun F => ?_
    rw [le_inf_iff, le_iff_le, le_iff_le, le_iff_le, sup_le_iff]; rfl
  have oc := Subgroup.isOpen_mono
    (show j.range ≤ j.range ⊔ d.ker from le_sup_left) (openEmbedding h).isOpen_range
  have fix : (fixedField (j.range ⊔ d.ker)).fixingSubgroup = j.range ⊔ d.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ oc⟩
  rw [e, finrank_eq_fixingSubgroup_index, fix]
  -- index of that join = index modulo inertia = residue degree.
  have im := j.range.index_map d
  rw [d.range_eq_top.mpr (AbsGal.degree_surjective ℚ_[p]), Subgroup.index_top, mul_one] at im
  have r : absResDegree K = resDegree ℚ_[p] K := by
    let := normedAlgebraOfIsometry _ (isometry_pClosure K p h)
    exact absResDegree_eq K p
  have : NeZero (resDegree ℚ_[p] K) := ⟨r ▸ (absResDegree_pos K).ne'⟩
  rw [← im, j.degree_image hc, ZHat.index_pow, r]

variable [PeriodRings] [PeriodRingFacts]
    (X : FRep (QpBar p) (AbsGal K)) (H : OpenSubgroup (AbsGal K))

local notation "k" => QpBar p
local notation "D'" => D h X H
local notation "φ" => PT.stPhi p k X

private theorem W_eq_pow (w : LocalWeil K) (hw : LocalWeil.toGalois K w ∈ H) (n : ℕ)
    (hn : -(deg w * absResDegree K) = n)
    {x} (hx : x ∈ D') :
    W h X w x = (φ ^ n) x := by
  have hy := (Fn_mem h X H _ (-(deg w * absResDegree K))).mpr hx
  rw [W, (mem_D _ _ _).mp hy _ hw, hn, zpow_natCast]
  rw [LinearEquiv.pow_apply, End.pow_apply]; rfl

variable [LocalWDData] (hx : X.LocalGeometric) (c : Comparison h)
local notation "t" => c.map X hx

/-- Joint injectivity on periods (no semistability assumption). -/
private theorem detect {x} (hD : x ∈ D') (ht : ∀ γ, t γ x = 0) : x = 0 := by
  let Z := D' ⊓ ⨅ γ, LinearMap.ker (t γ)
  have z (y) : y ∈ Z ↔ y ∈ D' ∧ ∀ γ, t γ y = 0 := by simp [Z]
  have hz := (z x).mpr ⟨hD, ht⟩
  -- Z stable by constants, so also by the fiber projectors.
  have reg := BSt.regular (open_range h H)
  have stable (a) (y) (hy : y ∈ Z) :
      PT.rmul _ _ _ (BSt.base (gal h H) a) y ∈ Z := by
    obtain ⟨dy, ty⟩ := (z y).mp hy
    refine (z _).mpr ⟨reg.rmul_mem_periods (res X H) (reg.fixed a) dy, fun γ => ?_⟩
    rw [(c.realizes X hx γ H).scalar a y dy, ty, smul_zero]
  have := fixedUnram.finite (open_range h H)
  rw [← PT.sum_project (BSt.base (gal h H)) x]
  refine Finset.sum_eq_zero fun τ _ => ?_
  obtain ⟨γ, rfl⟩ := c.factor_surjective H τ
  obtain ⟨dy, ty⟩ := (z _).mp (PT.project_mem_of_stable _ stable (factor h H γ) hz)
  exact congrArg Subtype.val ((c.realizes X hx γ H).injective
    (a₁ := ⟨_, dy, PT.project_mem _ _ _⟩) (a₂ := 0) ((ty γ).trans (map_zero _).symm))

include hx c

private theorem phi_ss (hs : X.localWD.Fss) :
    End.IsSemisimple ((res X H).DStPhi (gal h H)) := by
  -- A negative-degree Weil element acting over H.
  let w₀ := (frob (LocalWeil K))⁻¹
  have hi : H.toSubgroup.index ≠ 0 := Nat.card_pos.ne'
  obtain ⟨m, hm, -, hm'⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi
    (LocalWeil.toGalois K w₀)
  let w := w₀ ^ m
  have hw : LocalWeil.toGalois K w ∈ H := by rw [map_pow]; exact hm'
  let n := m * absResDegree K
  have eq : -(deg w * absResDegree K) = n := by simp [w, w₀, n]
  -- Comparison maps intertwine.
  let A : End k D' := (res X H).DStPhi (gal h H)
  let B := X.localWD.r.ρ w
  let T (γ) : D' →ₗ[k] X.localWD.r := (t γ).domRestrict D'
  have commute (γ) : Semiconj (T γ) (A ^ n : End k D') B := by
    have up : Semiconj (D').subtype A φ := fun _ => rfl
    intro x
    change t γ ((D').subtype ((A ^ n) x)) = _
    rw [End.pow_apply, up.iterate_right, ← End.pow_apply, Submodule.subtype_apply,
      ← W_eq_pow _ _ _ w hw n eq x.property]
    exact (c.realizes X hx γ H).W w _ x.property
  have := (c.factors X H).finite
  have ssB : Jordan.ss B = B := Jordan.ss_eq_self.mpr (hs.ρ w)
  -- Nilpotent part maps to zero everywhere.
  have ssA : (A ^ n).IsSemisimple := by
    rw [← Jordan.ss_eq_self]
    refine LinearMap.ext fun x => sub_eq_zero.mp ?_
    let y := Jordan.ss (A ^ n) x - (A ^ n) x
    refine Subtype.ext (detect h X H hx c y.property (fun γ => ?_))
    change T γ (Jordan.ss (A ^ n) x - (A ^ n) x) = 0
    rw [map_sub, Jordan.semiconj_ss _ (commute γ), ssB, commute γ, sub_self]
  have hu : IsUnit A := (End.isUnit_iff _).mpr ((res X H).DStPhi_bijective _)
  have hn : 0 < n := Nat.mul_pos hm (absResDegree_pos K)
  exact (Jordan.semisimple_pow_iff hu hn).mp ssA

-- Directly at the base field (semistable case).
private theorem st_reads (hx' : (res X ⊤).StAdmissible (gal h ⊤))
    {w : LocalWeil K} (hw : deg w = 1) (τ) :
    StReads (gal h ⊤) (res X ⊤) τ (X.localWD.r.charpoly w) := by
  obtain ⟨γ, rfl⟩ := c.factor_surjective ⊤ τ
  have r := c.realizes X hx γ ⊤
  have a := c.factors X ⊤
  have exp := a.expected hx'
  have := fixedUnram.finite (open_range h ⊤)
  let τ := factor h ⊤ γ
  refine ⟨(FRep.Admissible.comparison hx' (BSt.regular (open_range h ⊤))).finrank_fiber τ, ?_⟩
  let F₀ := stFiber (gal h ⊤) (res X ⊤) τ
  let e : F₀ ≃ₗ[k] X.localWD.r :=
    LinearEquiv.ofBijective ((t γ).domRestrict F₀) ⟨r.injective, r.surjective exp⟩
  -- Transport w operator to periods.
  let ρ := X.localWD.r.ρ
  let T := e.symm.conj (ρ w)
  have := FiniteDimensional.of_injective e.toLinearMap e.injective
  refine ⟨this, T, fun x => ?_, e.symm.charpoly_conj (ρ w)⟩
  -- W w⁻¹ is its inverse and acts by the positive power of φ.
  have y := (T x).property
  have yt : t γ (T x) = ρ w (e x) := e.apply_symm_apply _
  rw [show finrank ℚ_[p] (fixedUnram (gal h ⊤)) = _ from unram_degree h]
  refine Eq.trans (W_eq_pow h X ⊤ w⁻¹ trivial (absResDegree K) (by simp [hw]) y.1).symm ?_
  have norm : Normalizes ⊤ w⁻¹ := Subgroup.le_normalizer (H := ⊤) trivial
  refine congrArg Subtype.val (show (⟨_, a.W _ norm τ _ y⟩ : F₀) = x from e.injective ?_)
  change t γ (W _ _ _ _) = e x
  rw [r.W _ _ y.1, yt, ← End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

public theorem conclusions [LocalWDCrisAPI] : Conclusions h X where
  allowed := open_range h
  good hu := by
    have hc : X.CrisAdmissible (pGal K p h) :=
      (hx.localWDCris _ (isometry_pClosure K p h)).unramified.mp hu
    have hc' : (res X ⊤).CrisAdmissible (gal h ⊤) :=
      FRep.Admissible.comp hc _
    exact ⟨crystalline _ _ (open_range h ⊤) hc', fun _ a τ =>
      of_stReads (open_range h ⊤) hc'
        (st_reads h X hx c (st_of_cris _ _ hc') a τ)⟩
  semisimple hs H :=
    let a := phi_ss h X H hx c hs
    ⟨a, fun Y => semisimple_descend _ (open_range h H) a Y⟩

end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Periods
