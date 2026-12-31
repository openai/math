module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Instrument
import Mathlib.Logic.Equiv.Fintype

/-!
# Choosing wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open Probability.Langlands.Cov Noise Fwd

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem basisFun_eq_axis (i : ι) :
    EuclideanSpace.basisFun ι ℂ i = axis i := by
  rw [axis, EuclideanSpace.basisFun_apply]

@[simp] theorem norm_axis (i : ι) : ‖axis i‖ = 1 := by
  rw [← basisFun_eq_axis, OrthonormalBasis.norm_eq_one]

theorem axis_linearIndependent : LinearIndependent ℂ (axis : ι → Vec ι) := by
  rw [← funext basisFun_eq_axis]
  exact (EuclideanSpace.basisFun ι ℂ).orthonormal.linearIndependent

theorem axis_ne_zero (i : ι) : axis i ≠ 0 := axis_linearIndependent.ne_zero i

/-- Extend columns to a frame. -/
theorem exists_frame {κ : Type} [Finite κ] (e : κ ↪ ι)
    {x : κ → Vec ι} (hx : LinearIndependent ℂ x) :
    ∃ F : Frame ι, ∀ j, ev F (axis (e j)) = x j := by
  have hx' := (linearIndepOn_id_range_iff hx.injective).mpr hx
  let a := (EuclideanSpace.basisFun ι ℂ).toBasis
  let b := Module.Basis.extend hx'
  let f : κ → hx'.extend (Set.subset_univ _) :=
    fun j ↦ ⟨x j, hx'.subset_extend (Set.subset_univ _) ⟨_, rfl⟩⟩
  let h := a.indexEquiv b
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (h ∘ e) f
    (h.injective.comp e.injective) (fun _ _ h ↦ hx.injective (congrArg Subtype.val h))
  let L := a.equiv b (h.trans σ)
  let t := Matrix.toLpLinAlgEquiv (n := ι) (R := ℂ) 2
  refine ⟨Units.map t.symm.toAlgHom.toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv L), fun j ↦ ?_⟩
  change t (t.symm L.toLinearMap) _ = _
  rw [t.apply_symm_apply, ← basisFun_eq_axis]
  change (a.equiv b (h.trans σ)) (a (e j)) = _
  rw [Module.Basis.equiv_apply, show (h.trans σ) (e j) = f j from hσ j]
  exact Module.Basis.extend_apply_self hx' _

@[simp] theorem sight_sight (F : Frame ι) (b : Ori) : sight (sight F b) b = F := by
  cases b <;> simp [sight]

theorem Sensor.vec_ne_zero (w : Sensor ι) (b : Ori) : w.vec b ≠ 0 := by
  unfold vec
  split
  · exact axis_ne_zero _
  · rw [Ne, map_eq_zero_iff _ (ev_injective _)]
    exact axis_ne_zero _

theorem Sensor.exists_vec [Nonempty ι] (b : Ori) {x : Vec ι} (hx : x ≠ 0) :
    ∃ w : Sensor ι, w.vec b = x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let e : Unit ↪ ι := ⟨fun _ ↦ i, fun _ _ _ ↦ rfl⟩
  obtain ⟨F, hF⟩ := exists_frame e (x := fun _ ↦ x) (linearIndependent_unique_iff.mpr hx)
  refine ⟨⟨i, some (sight F b)⟩, ?_⟩
  change ev (sight (sight F b) b) (axis i) = _
  rw [sight_sight]
  exact hF ()

namespace Sensor

open _root_.Matrix

def factor (z : ℂ) : ℂ := if z ≠ 0 then z else 1

theorem scalarFrame_val (z : ℂ) : (scalarFrame ι z).val = factor z • 1 := by
  by_cases h : z ≠ 0 <;> simp [scalarFrame, factor, h]

theorem scalarFrame_inv_val (z : ℂ) : (scalarFrame ι z)⁻¹.val = (factor z)⁻¹ • 1 := by
  by_cases h : z ≠ 0
  · rw [scalarFrame, dite_eq_left h, factor, ite_eq_left h]; rfl
  · simp [scalarFrame, factor, h]

theorem vec_dial (i : ι) (b : Ori) {z : ℂ} (hz : z ≠ 0) :
    (dial i b z).vec b = z • axis i := by
  have h : (sight (scalarFrame ι (match b with
      | .low => star z
      | .high => z⁻¹)) b).val = z • 1 := by
    cases b
    · simp [sight, scalarFrame_val, factor, hz]
    · rw [sight, scalarFrame_inv_val]
      simp [factor, hz]
  unfold vec dial
  apply WithLp.ofLp_injective
  cases b <;> rw [ofLp_ev, h, smul_mulVec, one_mulVec] <;> rfl

end Sensor

namespace Instrument

open Sensor

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ κ : Type} [Fintype υ] [Fintype κ]
  (d : Instrument s υ)

theorem eye_bare_select (e : κ ↪ ι) [DecidableEq κ] (i : κ) :
    (d.eye (.bare i)).trans (auxSelect d.W e) = d.eye (.bare (e i)) := by
  simp [eye, bare, wireCoord, wireSelect, auxSelect,
    Port.trans_assoc]
  rw [← Port.trans_assoc, Port.coord_select_const]

private def turn (z : ℂ) (p : d.W × d.W) : d.W × d.W :=
  let u := factor z
  let a := p.1 + d.pal.lin (-u⁻¹) p.2
  let b := p.2 + d.pal.lin (u - 1) a
  let c := a + d.pal.lin 1 b
  (c, b + d.pal.lin (u⁻¹ - 1) c)

private def readPair {W : Type} (i : κ) (p : (κ → W) × (κ → W)) : W × W :=
  (p.1 i, p.2 i)

private theorem turn_coord [Thermal] (z : ℂ) (i : ι) (p : Aux d.W ι) :
    readPair i (d.pal.doubleGate (scalarFrame ι z) p) = d.turn z (readPair i p) := by
  have lin (a : ℂ) (x : ι → d.W) :
      d.pal.linMat (a • 1) x i = d.pal.lin a (x i) := by
    rw [Palette.linMat, Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [Ne.symm h]
      exact (exact_palette ..).lin_zero _
    · simp
  have lin_one (x : ι → d.W) : d.pal.linMat 1 x i = d.pal.lin 1 (x i) := by
    simpa only [one_smul] using lin 1 x
  have sub (a : ℂ) : a • 1 - (1 : Matrix ι ι ℂ) = (a - 1) • 1 := by rw [sub_smul, one_smul]
  rcases p with ⟨x,y⟩
  rw [Palette.doubleGate_apply, scalarFrame_val, scalarFrame_inv_val]
  simp only [← neg_smul, sub, readPair, Pi.add_apply, lin, lin_one]
  rfl

private theorem pair_ext {x y : Aux d.W κ}
    (h : ∀ i, readPair i x = readPair i y) : x = y :=
  Prod.ext (funext fun i ↦ congrArg Prod.fst (h i)) (funext fun i ↦ congrArg Prod.snd (h i))

private theorem turn_select [Thermal] (z : ℂ) [DecidableEq κ] (e : κ ↪ ι) :
    (d.pal.doubleGate (scalarFrame κ z)).symm.port.trans (auxSelect d.W e) =
    (auxSelect d.W e).trans (d.pal.doubleGate (scalarFrame ι z)).symm.port := by
  apply Port.ext
  intro x y
  apply (d.pal.doubleGate (scalarFrame ι z)).injective
  simp only [Port.put_trans, Port.get_port, Port.put_port, Lab.Gate.symm_symm,
    Lab.Gate.apply_symm_apply]
  apply pair_ext
  intro i
  rw [turn_coord]
  by_cases h : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := h
    simp only [readPair, auxSelect, wireSelect, Port.put_prod, Port.put_select]
    exact (d.turn_coord _ _ _).symm.trans
      (congrArg (readPair j) (Lab.Gate.apply_symm_apply _ y))
  · simp only [readPair, auxSelect, wireSelect, Port.put_prod,
      Port.put_select_of_notMem _ _ h]
    exact (d.turn_coord _ _ _).symm

theorem eye_dial_select [Thermal] (e : κ ↪ ι) [DecidableEq κ] (i : κ)
    (b : Ori) (z : ℂ) :
    (d.eye (.dial i b z)).trans (auxSelect d.W e) = d.eye (.dial (e i) b z) := by
  change ((d.eye (.bare i)).trans _).trans _ = _
  rw [Port.trans_assoc, turn_select, ← Port.trans_assoc, eye_bare_select]
  rfl

theorem run_read {e : κ ↪ ι} [DecidableEq κ]
    {w : Sensor κ} {w' : Sensor ι}
    (h : (d.eye w).trans (auxSelect d.W e) = d.eye w')
    (b : Ori) (r : d.Row) :
    d.S.run (plug _ (auxSelect d.W e)) (d.read b r w) = d.read b r w' := by
  rw [read, ← Rack.run_trans, ← plug_trans, h, read]

end Instrument

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics
