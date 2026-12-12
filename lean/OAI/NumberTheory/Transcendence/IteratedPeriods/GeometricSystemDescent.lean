module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.GeometricSystemFacts
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.Analysis.Nash.AlgebraicGerms
public import OAI.NumberTheory.Transcendence.Geo.Limit.BasicFacts

import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Reader
import OAI.NumberTheory.Transcendence.Geo.Spread.CellExamples
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.Proofs.GeometricComparisons
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Descent of geometric comparison systems

A geometric system over a complex subfield descends along restriction to a
finitely generated subfield. Choosing an algebraically independent tuple
gives a description of the new field by the tuple's algebraic closure.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry CategoryTheory Filter Groups RSys MumfordTate Cell Fields OAI.Analysis.Nash

section ModelFields

variable {k l : Type} [Field k] [Field l] {K : IntermediateField ℚ ℂ}
variable {I : Type*} (R : FrameRule K I) (s : k →+* ℂ) (t : l →+* ℂ)

def CellSystemsOver : Pred K I :=
  fun n _ _ Z => ∃ (X : Cell (SchFT k)) (i : ℤ) (r : X.Frames s i n), R.obj r = Z

abbrev SystemsOver : Pred K I :=
  (CellSystemsOver R s).Generate

lemma systemsOver_tensorClosed : (SystemsOver R s).TensorClosed :=
  (CellSystemsOver R s).tensorClosed_generate

namespace SystemsOver

variable {s t} {n : Type} [DecidableEq n] [Fintype n]
  {Z : RSys K I n} {X : Cell (SchFT k)} {i : ℤ}

theorem cell (r : X.Frames s i n) : SystemsOver R s (R.obj r) :=
  .of ⟨X,i,r,rfl⟩

variable {R} [Frames.Existence]

lemma mono (h : R.Natural) (ht : LandsIn t K) {u : k →+* l} (hu : t.comp u = s) :
    SystemsOver R s ≤ SystemsOver R t := by
  refine Pred.generate_le ?_ (systemsOver_tensorClosed ..)
  rintro _ _ _ _ ⟨X,i,r,rfl⟩
  let b := (X.bch (Sp.map u)).frames t i
  exact Pred.Generate.subquotient (cell R b)
    (.of_mono (h.along ht (X.bc _) hu r b)
      ((LinearMap.injective_toMatrixOver_mulVec ..).mpr
        ((X.isCart_bc _).bijective_pullB ..).1))

lemma maximal (h : R.Natural) (hs : LandsIn s K) :
    SystemsOver R s ≤ SystemsOver R (algebraMap K ℂ) := mono h .val hs.comp_lift

end SystemsOver


namespace SystemsOver

variable {R} {s t} {n : Type} [DecidableEq n] [Fintype n]
  {Z : RSys K I n} {X : Cell (SchFT k)} {i : ℤ}
  [Frames.Existence] [Spread.BasicFacts.{0}]

open Filter

variable [CharZero k]

lemma eventually_cell (h : R.Natural) (hs : LandsIn s K)
    (r : X.Frames s i n) :
    ∀ᶠ c : Finset k in atTop,
      let L := IntermediateField.adjoin ℚ (c : Set k)
      ∃ (m : FI) (Z' : RSys K I m),
        CellSystemsOver R (s.comp (algebraMap L k)) Z' ∧ (R.obj r).Subquotient Z' := by
  refine (Spread.cell_descends_alg ℚ X @IsSeparated (fun _ => inferInstance)).mono ?_
  rintro c ⟨Y,-,⟨e⟩⟩
  let L := IntermediateField.adjoin ℚ (c : Set k)
  let u := L.val.toRingHom
  let f : Along X Y (Sp.map u) := (Y.bc _).lcomp e.hom
  have hf : f.IsCart := (Y.isCart_bc _).lcomp _
  obtain ⟨m,⟨b⟩⟩ := Y.exists_frames (s.comp u) i
  exact ⟨.of (Fin m), _, ⟨Y,i,b,rfl⟩,
    .of_epi (h.along hs f rfl b r)
      ((LinearMap.surjective_toMatrixOver_mulVec ..).mpr (hf.bijective_pullB ..).2)⟩

lemma eventually_adjoin (h : R.Natural) (hs : LandsIn s K)
    (hz : SystemsOver R s Z) :
    ∀ᶠ c : Finset k in atTop,
      SystemsOver R (s.comp (algebraMap (IntermediateField.adjoin ℚ (c : Set k)) k)) Z := by
  induction hz with
  | of g =>
    obtain ⟨_,_,r,rfl⟩ := g
    exact (eventually_cell h hs r).mono
      (by rintro _ ⟨_,_,w,a⟩; exact .subquotient (.of w) a)
  | unit => exact Eventually.of_forall fun _ => .unit
  | sum _ _ ih jh => exact (ih.and jh).mono fun _ a => .sum a.1 a.2
  | tens _ _ ih jh => exact (ih.and jh).mono fun _ a => .tens a.1 a.2
  | dual _ ih => exact ih.mono fun _ a => .dual a
  | subquotient _ e ih => exact ih.mono fun _ a => .subquotient a e

end SystemsOver


end ModelFields

section FieldDescent

variable {K : IntermediateField ℚ ℂ}
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

section BaseField
variable {k : Type} [Field k] {s : k →+* ℂ} {Z : RSys K HT n}

variable [ArchTheory]

public lemma GeometricSystem.systemsOver_base (hz : GeometricSystem K Z) :
    SystemsOver (archRule K) (algebraMap K ℂ) Z := by
  refine RSys.Pred.generate_le ?_ (systemsOver_tensorClosed ..) _ _ _ _ hz
  rintro _ _ _ _ ⟨r, hr⟩
  exact SystemsOver.maximal (archRule_natural K) hr _ _ _ _ (SystemsOver.cell _ r)

end BaseField

section Descend
open IntermediateField

private noncomputable def generatedField (c : Finset K) : IntermediateField ℚ ℂ :=
  (adjoin ℚ (c : Set K)).map (show K →ₐ[ℚ] ℂ from K.val)

private lemma eventually_mem_generatedField {z : ℂ} (hz : z ∈ K) :
    ∀ᶠ c : Finset K in atTop, z ∈ generatedField c := by
  let x : K := ⟨z, hz⟩
  filter_upwards [eventually_ge_atTop ({x} : Finset K)] with c hc using
    ⟨x, subset_adjoin _ _ (hc (Finset.mem_singleton_self _)), rfl⟩

private lemma eventually_isHom_restrict {X : RSys K HT n} {Y : RSys K HT m} {f}
    (hf : X.IsHom Y f) :
    ∀ᶠ c : Finset K in atTop,
      (X.restrict (generatedField c) id).IsHom (Y.restrict (generatedField c) id) f := by
  have h : ∀ᶠ c : Finset K in atTop, IsRationalPoint (generatedField c) (X.dR Y f) := by
    have := hf.rat_dR
    simp only [isRationalPoint_matrix_iff, isRationalPoint_iff_mem, eventually_all] at *
    exact fun i j ↦ eventually_mem_generatedField (this i j)
  exact h.mono fun _ hc ↦ ⟨hf.rat, hc, hf.comm⟩

private lemma eventually_subquotient_restrict {X : RSys K HT n} {Y : RSys K HT m}
    (h : X.Subquotient Y) :
    ∀ᶠ c : Finset K in atTop,
      (X.restrict (generatedField c) id).Subquotient (Y.restrict (generatedField c) id) := by
  obtain ⟨M, Z, i, p, hi, hj, hp, hs⟩ := h
  filter_upwards [eventually_isHom_restrict hi, eventually_isHom_restrict hp] with c u v using
    ⟨M, _, i, p, u, hj, v, hs⟩

private lemma eventually_geometricSystem_restrict {c : Finset K} {Z : RSys K HT n}
    (hz : SystemsOver (archRule K) ((algebraMap K ℂ).comp
      (algebraMap (adjoin ℚ (c : Set K)) K)) Z) :
    ∀ᶠ d : Finset K in atTop, GeometricSystem (generatedField d) (Z.restrict (generatedField d) id) := by
  induction hz with
  | of h =>
    obtain ⟨_, _, r, rfl⟩ := h
    filter_upwards [eventually_ge_atTop c] with d hd
    exact GeometricSystem.cell r (fun x ↦ ⟨x, adjoin.mono _ _ _ hd x.property, rfl⟩)
  | unit => exact .of_forall fun _ ↦ GeometricSystem.unit
  | sum _ _ h k => exact (h.and k).mono fun _ a ↦ a.1.sum a.2
  | tens _ _ h k => exact (h.and k).mono fun _ a ↦ a.1.tens a.2
  | dual _ h => exact h.mono fun _ a ↦ a.dual
  | subquotient _ sq h =>
    exact (h.and (eventually_subquotient_restrict sq)).mono fun _ a ↦ a.1.subquotient a.2

public lemma GeometricSystem.exists_fg_restrict [ArchTheory] [Spread.BasicFacts.{0}]
    {Z : RSys K HT n} (hz : GeometricSystem K Z) :
    ∃ L ≤ K, L.FG ∧ GeometricSystem L (Z.restrict L id) := by
  obtain ⟨c, hc⟩ :=
    (SystemsOver.eventually_adjoin (archRule_natural K) .val hz.systemsOver_base).exists
  obtain ⟨d, hd⟩ := (eventually_geometricSystem_restrict hc).exists
  refine ⟨generatedField d, fun _ ⟨x, _, e⟩ ↦ e ▸ x.property, ?_, hd⟩
  rw [generatedField, adjoin_map]
  exact fg_adjoin_of_finite (d.finite_toSet.image _)

end Descend

end FieldDescent

/-- Descent to finitely generated subfields and algebraically independent parameters. -/
class GeometricSystemDescent : Prop extends GeometricSystemFacts where
  descend_fg {K} {n : Type} [DecidableEq n] [Fintype n] {X : RSys K HT n} (hx : GeometricSystem K X) :
    ∃ L ≤ K, L.FG ∧ GeometricSystem L (X.restrict L id)
  descend {K} {n : Type} [DecidableEq n] [Fintype n] {X : RSys K HT n} (hx : GeometricSystem K X) :
    ∃ (s : ℕ) (x : Fin s → ℂ),
      (∀ i, x i ∈ K) ∧ AlgebraicIndependent ℚ x ∧ GeometricSystem (aclQ x) (X.restrict (aclQ x) id)

namespace GeometricSystem
export GeometricSystemDescent (descend_fg descend)
end GeometricSystem

open IntermediateField in
public theorem GeometricSystemDescent.of_spread [GeometricSystemFacts] [ArchTheory] [Spread.BasicFacts.{0}] :
    GeometricSystemDescent where
  descend_fg hx := hx.exists_fg_restrict
  descend hx := by
    obtain ⟨L, hL, ⟨s, rfl⟩, g⟩ := hx.exists_fg_restrict
    obtain ⟨t, sub, ai, gen⟩ := exists_basis_subset ℚ (s : Set ℂ)
    let := (s.finite_toSet.subset sub).fintype
    let e := (Fintype.equivFin t).symm
    refine ⟨_, Subtype.val ∘ e, fun i => hL (subset_adjoin ℚ _ (sub (e i).2)),
      ai.comp e e.injective, g.base (adjoin_le_iff.mpr ?_)⟩
    rw [aclQ, e.surjective.range_comp, Subtype.range_coe]
    exact gen

public theorem CellSystemDescent.of_geometricSystemDescent [GeometricSystemDescent] : CellSystemDescent where
  descent r := (GeometricSystem.cell r .val).descend_fg

theorem GeometricSystemDescent.holds : GeometricSystemDescent :=
  @GeometricSystemDescent.of_spread GeometricSystemFacts.holds ArchTheory.assembled
    Spread.BasicFacts.assembled

end OAI.NumberTheory.Transcendence.IteratedPeriods
