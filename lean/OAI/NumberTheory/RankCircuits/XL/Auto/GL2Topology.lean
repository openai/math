module

public import OAI.NumberTheory.RankCircuits.XL.Auto.GL2
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Topologies
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Topology

namespace GL2

variable {R S : Type*} [CommRing R] [TopologicalSpace R] [CommRing S] [TopologicalSpace S]

/-- Topology via mathlib GL; both entries and inverse entries must converge. -/
instance : TopologicalSpace (GL2 R) := .induced toGL inferInstance

lemma inducing_toGL : IsInducing (toGL (R := R)) := ⟨rfl⟩

lemma continuous_toGL : Continuous (toGL (R := R)) :=
  inducing_toGL.continuous

def homeomorph : GL2 R ≃ₜ Matrix.GeneralLinearGroup (Fin 2) R where
  toEquiv := toGL.toEquiv
  continuous_toFun := continuous_toGL
  continuous_invFun := inducing_toGL.continuous_iff.mpr (by
    simpa [Function.comp_def] using continuous_id')

lemma continuous_mat : Continuous (mat (R := R)) :=
  Units.continuous_val.comp continuous_toGL


instance [T2Space R] : T2Space (GL2 R) :=
  homeomorph.symm.t2Space

instance [IsTopologicalRing R] : IsTopologicalGroup (GL2 R) :=
  inducing_toGL.isTopologicalGroup toGL

instance [IsTopologicalRing R] [T1Space R] [CompactSpace R] :
    CompactSpace (GL2 R) := by
  let : CompactSpace (Matrix (Fin 2) (Fin 2) R) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → R))
  exact homeomorph.symm.compactSpace

instance [DiscreteTopology R] : DiscreteTopology (GL2 R) :=
  homeomorph.symm.discreteTopology

lemma continuous_a : Continuous (a (R := R)) := continuous_mat.matrix_elem 0 0
lemma continuous_b : Continuous (b (R := R)) := continuous_mat.matrix_elem 0 1
lemma continuous_c : Continuous (c (R := R)) := continuous_mat.matrix_elem 1 0
lemma continuous_d : Continuous (d (R := R)) := continuous_mat.matrix_elem 1 1

/-- Test continuity via all entries including inverse entries. -/
lemma continuous_of_entries {X : Type*} [TopologicalSpace X] {f : X → GL2 R}
    (ha : Continuous fun x => (f x).a)
    (hb : Continuous fun x => (f x).b)
    (hc : Continuous fun x => (f x).c)
    (hd : Continuous fun x => (f x).d)
    (ia : Continuous fun x => ((f x)⁻¹).a)
    (ib : Continuous fun x => ((f x)⁻¹).b)
    (ic : Continuous fun x => ((f x)⁻¹).c)
    (id : Continuous fun x => ((f x)⁻¹).d)
    : Continuous f := by
  rw [inducing_toGL.continuous_iff, Units.continuous_iff]
  simp only [Function.comp_def, ← map_inv, val_toGL]
  constructor <;> apply continuous_matrix <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> simpa

lemma continuous_det [IsTopologicalRing R] : Continuous (det (R := R)) := by
  simpa [Function.comp_def] using
    Matrix.GeneralLinearGroup.continuous_det.comp (continuous_toGL (R := R))

lemma continuous_hom {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
    (f : G →* GL2 R)
    (ha : Continuous fun x => (f x).a)
    (hb : Continuous fun x => (f x).b)
    (hc : Continuous fun x => (f x).c)
    (hd : Continuous fun x => (f x).d)
    : Continuous f := by
  apply continuous_of_entries ha hb hc hd
  all_goals simp only [← map_inv]
  · exact ha.comp continuous_inv
  · exact hb.comp continuous_inv
  · exact hc.comp continuous_inv
  · exact hd.comp continuous_inv

lemma continuous_map [IsTopologicalRing R] {f : R →+* S} (hf : Continuous f) :
    Continuous (map f) :=
  continuous_hom _ (hf.comp continuous_a) (hf.comp continuous_b)
    (hf.comp continuous_c) (hf.comp continuous_d)

lemma continuous_upper [ContinuousNeg R] : Continuous (upper (R := R)) := by
  apply continuous_of_entries <;> simp [← upper_neg, continuous_const, continuous_neg, continuous_id']

lemma continuous_lower [ContinuousNeg R] : Continuous (lower (R := R)) := by
  apply continuous_of_entries <;> simp [← lower_neg, continuous_const, continuous_neg, continuous_id']

variable [IsTopologicalRing R]

lemma continuous_diagA : Continuous (diagA (R := R)) :=
  continuous_hom _ Units.continuous_val continuous_const continuous_const continuous_const

lemma continuous_diagD : Continuous (diagD (R := R)) :=
  continuous_hom _ continuous_const continuous_const continuous_const Units.continuous_val

lemma continuous_scalar : Continuous (scalar (R := R)) :=
  continuous_hom _ Units.continuous_val continuous_const continuous_const Units.continuous_val

end GL2

end OAI.NumberTheory.RankCircuits.XL.Auto
