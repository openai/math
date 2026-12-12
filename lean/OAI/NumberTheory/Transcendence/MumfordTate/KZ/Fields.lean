module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Capture
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.FieldsDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Artin

/-!
# KZ / geometric identification of period fields
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ

open AlgebraicGeometry

open MumfordTate Groups Cell Deep

variable {K : IntermediateField ℚ ℂ} {I : Type*} (R : FrameRule K I)

lemma geom_le_of_rat {A : Subalgebra K ℂ}
    (h : ∀ (X : Cell (SchFT ℚ)) (i : ℤ)
      (n : Type) (_ : DecidableEq n) (_ : Fintype n)
      (r : X.Frames (algebraMap ℚ ℂ) i n),
      matrixAlg K r.period ≤ A) :
    R.Geometric.periodRing ≤ A := by
  rw [FrameRule.Geometric, RSys.Pred.periodRing_generate, RSys.Pred.periodRing_le_iff]
  rintro n _ _ _ ⟨X, i, r, rfl⟩
  exact h X i n _ _ r

lemma geom_inv {X : Cell (SchFT ℚ)} {s : ℚ →+* ℂ} {i : ℤ}
    {n : Type} [DecidableEq n] [Fintype n] (r : X.Frames s i n) (a b) :
    r.period⁻¹ a b ∈ R.Geometric.periodRing :=
  RSys.Pred.inv_mem_periodRing (R.geometric_rat r) a b

lemma geom_artin [Geo.Comparison] {L : Type} [Field L] [NumberField L]
    (t : L →+* ℂ) (x : L) :
    t x ∈ R.Geometric.periodRing := by
  classical
  obtain ⟨v, rfl⟩ := (bijective_artinEval L).surjective x
  let r := artinFrames L (algebraMap ℚ ℂ)
  rw [← r.d.sum_repr v, map_sum, map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul, map_rat_smul, ← artinFrames_period]
  exact (R.Geometric.periodRing.restrictScalars ℚ).smul_mem (geom_inv R r t j) _

lemma geom_qbar [Geo.Comparison] {z : ℂ} (hz : z ∈ qbar) :
    z ∈ R.Geometric.periodRing := by
  let L := IntermediateField.adjoin ℚ {z}
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hz
  have : NumberField L := NumberField.of_module_finite ℚ _
  exact geom_artin R L.val.toRingHom ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩

/-- With qbar coefficients. -/
def geom [Geo.Comparison] : Subalgebra qbar ℂ :=
  { R.Geometric.periodRing with algebraMap_mem' := fun z => geom_qbar R z.2 }

lemma periodRing_le_geom [Geo.Comparison] [CellCapture] :
    periodRing ≤ geom R :=
  CellCapture.le (algebraMap ℚ ℂ) _ (fun _ _ => geom_inv R)

lemma field_le [Geo.Comparison] [CellCapture] :
    (periodField : Set ℂ) ⊆ R.Geometric.periodField := by
  let T : IntermediateField qbar ℂ :=
    { R.Geometric.periodField with algebraMap_mem' :=
      fun z => (R.Geometric.periodRing_le_periodField (geom_qbar R z.2)) }
  change periodField ≤ T
  exact IntermediateField.adjoin_le_iff.mpr
    (fun _ hz => R.Geometric.periodRing_le_periodField (periodRing_le_geom R hz))

lemma capture_periodField [Geo.Comparison] [CellCapture]
    (pp : PP) (K : IntermediateField ℚ ℂ)
    {ι : Type*} [Finite ι] (x : ι → ℂ) (hx : ∀ i, x i ∈ periodField) :
    ∃ (n : FI) (X : Sys K n), GeometricAt pp K X ∧ ∀ i, x i ∈ matrixField K X.P :=
  (sysRule pp K).closed.capture_periodField x (fun i => field_le _ (hx i))

lemma le_field [CellReverse] (hk : K ≤ qbar) :
    (R.Geometric.periodField : Set ℂ) ⊆ periodField := by
  let T : IntermediateField K ℂ :=
    { periodField with algebraMap_mem' :=
        fun z => periodField.algebraMap_mem ⟨_, hk z.2⟩ }
  change R.Geometric.periodField ≤ T
  rw [FrameRule.Geometric, RSys.Pred.periodField_generate, RSys.Pred.periodField_le_iff]
  rintro n _ _ _ ⟨X, i, r, rfl⟩
  rw [FrameRule.obj_P, ← matrixField_inv, matrixField_le_iff]
  exact fun a b => IntermediateField.subset_adjoin qbar _ (CellReverse.mem r a b)

lemma periodField_le [CellCapture] (pp : PP) :
    periodField ≤ (Geometric pp).periodField :=
  CellCapture.field_le (algebraMap ℚ ℂ) _ (fun _ _ r a b =>
    GeoPred.mem_periodField (geo := Geometric pp)
      (.dual ((sysRule pp ⊥).geometric_rat r)) b a)

lemma le_periodField [CellReverse] (pp : PP) :
    (Geometric pp).periodField ≤ periodField :=
  GeoPred.periodField_le_iff.mpr fun _ hx a b =>
    le_field _ (nf_le_qbar _) (RSys.Pred.mem_periodField hx a b)

theorem Fields.assemblyStep [Geo.Comparison] [CellCapture] [CellReverse] :
    Fields where
  arch hk := le_antisymm (le_field _ hk) (field_le _)
  sys _ _ hk := le_antisymm (le_field _ hk) (field_le _)
  geo pp := le_antisymm (le_periodField pp) (periodField_le pp)

variable [Fields]

lemma periodField_eq (pp : PP) : (Geometric pp).periodField = periodField :=
  Fields.geo pp

lemma arch_periodField : HGeometric.periodField = periodField :=
  SetLike.coe_injective (Fields.arch le_rfl)

lemma mem_periodField_of_hGeometric
    {n : Type} [DecidableEq n] [Fintype n] {X : HSys n}
    (hx : HGeometric X) (i j) :
    X.P i j ∈ periodField := by
  rw [← arch_periodField]
  exact RSys.Pred.mem_periodField hx i j

lemma _root_.OAI.NumberTheory.Transcendence.MumfordTate.HGeometric.matrixField_le_KZ
    {n : Type} [DecidableEq n] [Fintype n] {X : HSys n}
    (hx : HGeometric X) :
    matrixField qbar X.P ≤ periodField :=
  matrixField_le_iff.mpr (mem_periodField_of_hGeometric hx)

end OAI.NumberTheory.Transcendence.KZ
