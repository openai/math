module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.LinearAction
import OAI.NumberTheory.Transcendence.Schanuel.GridAction.Shears

/-!
# Linear action on microstates

Transpose converts the differential action on labels into the matrix action
on registers.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Microstates

namespace GridAction

open Filter StateSpace Matrix
open scoped Topology

variable {ι κ μ ν : Type}

def pull (A : Matrix ι κ ℂ) (v : ι → ℂ) (i : κ) : ℂ :=
  ∑' j, A j i * v j

variable [Facts] [Ready] (d : Microstates)

open Classical in
def wire [Finite ι] [Finite κ] (A : Matrix ι κ ℂ) : d.Pad κ → d.Pad ι :=
  if h : Function.Bijective (pull A) then stableAct (Equiv.ofBijective _ h).symm
  else Classical.ofNonempty

lemma wire_eq [Fintype ι] [Finite κ] {A : Matrix ι κ ℂ} (e : Chart κ ι)
    (h : ∀ v, e.symm v = Aᵀ *ᵥ v) :
    wire d A = stableAct e := by
  have he : pull A = e.symm := by
    funext v i
    rw [pull, tsum_fintype, h]
    rfl
  have hb : Function.Bijective (pull A) := he.symm ▸ e.symm.bijective
  rw [wire, dite_eq_left hb, show Equiv.ofBijective _ hb = e.symm from Equiv.ext (congrFun he)]
  rfl

section Invertible

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν]
  {A : Matrix ι κ ℂ} {B : Matrix κ ι ℂ}
  {C : Matrix μ ν ℂ} {D : Matrix ν μ ℂ}

lemma wire_inv (h : InversePair A B) : wire d A = stableAct (label h.symm.transpose) :=
  wire_eq d _ (fun _ => rfl)

lemma wire_mul {C : Matrix κ μ ℂ} {D : Matrix μ κ ℂ}
    (h : InversePair A B) (g : InversePair C D) (x : d.Pad μ) :
    wire d (A * C) x = wire d A (wire d C x) := by
  rw [wire_inv d h, wire_inv d g, ← stableAct_trans (stable_label _) (stable_label _)]
  refine congrFun (wire_eq d _ ?_) _
  intro v
  change Cᵀ *ᵥ Aᵀ *ᵥ v = _
  rw [mulVec_mulVec, transpose_mul]

lemma wire_blocks (h : InversePair A B) (g : InversePair C D) :
    wire d (fromBlocks A 0 0 C) =
      stableAct (side (label h.symm.transpose) (label g.symm.transpose)) := by
  refine wire_eq d _ fun v => ?_
  rw [fromBlocks_transpose, transpose_zero, transpose_zero, fromBlocks_mulVec,
    zero_mulVec, zero_mulVec, add_zero, zero_add]
  rfl

omit [Facts] [Ready] in
lemma invert_near (h : InversePair A B) :
    ∃ g, Tendsto g (𝓝 A) (𝓝 B) ∧ ∀ᶠ X in 𝓝 A, InversePair X (g X) := by
  let shift (X : Matrix ι κ ℂ) := B * X
  have hs : Tendsto shift (𝓝 A) (𝓝 1) := by
    rw [← h.left]
    exact (continuous_const.matrix_mul continuous_id).tendsto A
  refine ⟨fun X => (shift X)⁻¹ * B, ?_, ?_⟩
  · have hi := (continuousAt_matrix_inv (1 : Matrix κ κ ℂ) (by
      rw [det_one, show Ring.inverse = _ from funext (fun z : ℂ => Ring.inverse_eq_inv z)]
      exact continuousAt_inv₀ one_ne_zero)).tendsto.comp hs
    rw [inv_one] at hi
    have hm : Continuous (fun x : Matrix κ κ ℂ => x * B) :=
      continuous_id.matrix_mul continuous_const
    simpa only [Matrix.one_mul] using! (hm.tendsto 1).comp hi
  · have hd : Tendsto (fun X => (shift X).det) (𝓝 A) (𝓝 1) := by
      simpa only [id_eq, det_one] using! (continuous_id.matrix_det.tendsto 1).comp hs
    filter_upwards [hd.eventually (eventually_ne_nhds one_ne_zero)] with X hX
    have hm := h.mul (InversePair.of_det (isUnit_iff_ne_zero.mpr hX))
    have : A * shift X = X := by unfold shift; rw [← Matrix.mul_assoc, h.right, Matrix.one_mul]
    rwa [this] at hm

lemma balance_wire (h : InversePair A B) (x : d.Pad κ) (y : d.Pad ι) :
    (d.splitGrade (act (balance Bᵀ Aᵀ) (d.tensor x y))).1 = wire d A x := by
  rw [wire_inv d h, balance_label h.symm.transpose]

lemma continuousAt_wire (h : InversePair A B) (x : d.Pad κ) :
    ContinuousAt (fun p => wire d p.1 p.2) (A,x) := by
  obtain ⟨g, hg, he⟩ := invert_near h
  let y : d.Pad ι := Classical.ofNonempty
  let l := 𝓝 (A,x)
  have ha : Tendsto Prod.fst l (𝓝 A) := continuous_fst.tendsto _
  have hx : Tendsto (fun p => d.tensor p.2 y) l (𝓝 (d.tensor x y)) :=
    (d.continuous_tensor continuous_snd continuous_const).tendsto _
  have ht := tendsto_act_balance
    ((continuous_id.matrix_transpose.tendsto _).comp (hg.comp ha))
    ((continuous_id.matrix_transpose.tendsto _).comp ha) hx
  change Tendsto (fun p => wire d p.1 p.2) l (𝓝 (wire d A x))
  rw [← balance_wire d h x y]
  refine ((d.continuous_splitGrade.fst.tendsto _).comp ht).congr' ?_
  filter_upwards [ha.eventually he] with p hp
  exact balance_wire d hp _ _

end Invertible

lemma wire_pmat [Finite ι] [Finite κ] [DecidableEq ι]
    (e : ι ≃ κ) (x : d.Pad ι) : wire d (e.pmat ℂ) x = d.reindex e x := by
  classical
  let _ := Fintype.ofFinite κ
  rw [wire_eq d (reindexChart e), stableAct_reindexChart]
  intro v
  rw [Equiv.pmat_transpose, Equiv.pmat_mulVec]
  rfl

lemma wire_one [Finite ι] [DecidableEq ι] (x : d.Pad ι) :
    wire d (1 : Matrix ι ι ℂ) x = x := by
  rw [← Equiv.pmat_refl, wire_pmat, reindex_refl]

lemma wire_upper [Fintype ι] [Finite κ] [DecidableEq ι] [DecidableEq κ]
    (F : Matrix ι κ ℂ) :
    wire d (fromBlocks 1 F 0 1) = act (slant Fᵀ) := by
  let _ := Fintype.ofFinite κ
  rw [wire_eq d (slant Fᵀ)]
  · exact funext (stableAct_cut (cut_slant _))
  · intro v
    rw [fromBlocks_transpose, transpose_one, transpose_one, transpose_zero, fromBlocks_mulVec,
      one_mulVec, one_mulVec, zero_mulVec, add_zero, add_comm]
    rfl

def solution : d.GLData where
  act := wire d
  one := wire_one d
  mul := wire_mul d
  pmat := wire_pmat d
  isometry h := by
    rw [wire_inv d h]
    exact isometry_stableAct (stable_label _)
  wMap h := by
    rw [wire_inv d h]
    exact wMap_stableAct (stable_label _)
  continuousAt := continuousAt_wire d
  tensor h g x y := by
    rw [wire_blocks d h g, wire_inv d h, wire_inv d g]
    exact stableAct_side (stable_label _) (stable_label _) x y
  splitGrade h g z := by
    rw [wire_blocks d h g, wire_inv d h, wire_inv d g]
    exact splitGrade_stableAct (stable_label _) (stable_label _) z
  upper F _ _ hx := by
    rw [wire_upper]
    exact (realizes_slant tendsto_const_nhds).realizes hx

end GridAction

public theorem Microstates.GLAction.of_estimates : GLAction where
  exists_data d := ⟨GridAction.solution d⟩

end OAI.NumberTheory.Transcendence.Schanuel
