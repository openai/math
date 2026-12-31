module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hiss
public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.Swell
public import OAI.NumberTheory.Langlands.LatticeModifications.SizeStable
public import OAI.NumberTheory.Langlands.LatticeModifications.Agrees

/-!
# Rolling along a meromorphic gauge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gauge

open AlgebraicGeometry.Langlands

open Topology Filter _root_.OAI.NumberTheory.Langlands.Witt
open scoped Berk Witt.Bounded.SupNorm

variable {p n : ℕ} [Fact p.Prime] {E K A : Type}
  [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  [CharP K p] [PerfectRing K p]
  [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A] [Nontrivial A]

local notation "B" => WB p K
local notation "M" => MF p K
local notation "N" => MF p (Ban K A)


open Hiss

variable [Finite E] {z : A →ₐ[K] K} (t : Tag p K)

private lemma roll_matrix (d : ℝ) (x : Gauge n E N)
    (hx : map (merEval p z) x = 1) :
    ∀ᶠ w in 𝓝 z, ∃ y : MatFamily n E B,
      (∀ e i j, (y-1) e i j ∈ Ideal.span {t.mer}) ∧
      MatFamily.Pole (matrix (map (merEval p w) x) - MatFamily.map MF.ofWB y) d := by
  let a := matrix x - 1
  have ha : MatFamily.map (merEval p z) a = 0 := by
    rw [show a = _ - _ from rfl,map_sub,map_one,← matrix_map,hx,map_one,sub_self]
  have key : ∀ᶠ w in 𝓝 z, ∀ e i j, ∃ b, ‖merEval p w (a e i j) - MF.ofWB (t.mer * b)‖ ≤ Real.exp d := by
    simp only [eventually_all]
    exact fun e i j => drops_tag _ (congrArg (fun m => m e i j) ha) (Real.exp_pos _) t
  filter_upwards [key] with w hw
  choose b hb using hw
  let m : MatFamily n E B := fun e => Matrix.of (fun i j => t.mer * b e i j)
  refine ⟨1+m,fun e i j => ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr ⟨_,rfl⟩
  · rw [map_add,map_one, ← sub_sub, matrix_map, ← map_one (MatFamily.map (merEval p w)),
      ← map_sub]
    exact hb

private lemma roll_one (d : ℝ) (x : Gauge n E N)
    (hx : map (merEval p z) x = 1) :
    ∀ᶠ w in 𝓝 z, ∃ y, Congr (Ideal.span {t.mer}) y 1 ∧
      (map (merEval p w) x).Agrees (map MF.ofWB y) d := by
  obtain ⟨a,ha,hb⟩ : ∃ a, 0 ≤ a ∧ x.Pole a :=
    let ⟨a,h⟩ := x.exists_pole
    ⟨max a 0,le_max_right ..,h.mono (le_max_left ..)⟩
  obtain ⟨c,hc⟩ := exists_gt (max a (d+2*a))
  rw [max_lt_iff] at hc
  filter_upwards [roll_matrix t (-c) x hx, roll_matrix t (-c) x⁻¹ (by rw [map_inv,hx,inv_one])]
    with w hy hy'
  obtain ⟨y,h,hy⟩ := hy
  obtain ⟨y',-,hy'⟩ := hy'
  rw [map_inv] at hy'
  obtain ⟨g,rfl,hg⟩ := (hb.map _ (MF.norm_map_le _ _)).recover _ MF.norm_ofWB ha hc.1 hy hy'
  refine ⟨g,?_,hg.mono (by linarith [hc.2])⟩
  rw [congr_iff,map_one]
  exact h

/-- Compared with its value at the base point, up to a right correction
congruent to identity mod the tag. -/
lemma rolling (d : ℝ) (x : Gauge n E N) (z : A →ₐ[K] K) :
    ∀ᶠ w in 𝓝 z, ∃ g, Congr (Ideal.span {t.mer}) g 1 ∧
      (map (merEval p z) x).Agrees (map (merEval p w) x * map MF.ofWB g) d := by
  let a := map (merEval p z) x
  let y := x⁻¹ * map static a
  have eq (w : A →ₐ[K] K) : map (merEval p w) y = (map (merEval p w) x)⁻¹ * a := by
    unfold y
    rw [map_mul,map_inv]
    congr 1
    ext; exact eval_static ..
  have h : map (merEval p z) y = 1 := (eq _).trans (inv_mul_cancel _)
  obtain ⟨b,hb⟩ := x.exists_pole
  filter_upwards [roll_one t (d+b) y h] with w hw
  obtain ⟨g,hg,hw⟩ := hw
  have := hw.mul_left (hb.map (merEval p w) (MF.norm_map_le _ _))
  rw [eq,mul_inv_cancel_left,add_sub_cancel_right] at this
  exact ⟨g,hg,this⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge
