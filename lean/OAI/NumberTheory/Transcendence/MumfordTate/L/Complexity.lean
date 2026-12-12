module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Payload
public import OAI.NumberTheory.Transcendence.Curves.Localization.Geometry

/-!
# Complexity of a measurement

Interface to track effectivity in paper 1 §E. Only geometry and Betti lattice
data; not even the flat writer coordinates need to be bounded.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Curves.Kernel Filter

lemma eventually_jetGeometry (B : Base) : ∀ᶠ R in atTop, JetGeometry B R := by
  filter_upwards [eventually_geometry B.poles, eventually_ge_atTop (10 / (B.a:ℝ)),
    eventually_ge_atTop (B.a.den:ℝ)] with R h hc hd
  exact ⟨h, (div_le_iff₀ B.pos_real).mp hc, hd⟩

namespace JetGeometry

variable {B : Base} {R R' : ℝ}

lemma mono (h : JetGeometry B R) (hle : R ≤ R') : JetGeometry B R' :=
  ⟨h.toGeometry.mono hle, h.clear.trans (mul_le_mul_of_nonneg_right hle B.pos_real.le),
    h.denom.trans hle⟩

lemma inCore (h : JetGeometry B R) (x : B.plane)
    (hx : 1 / R ≤ ‖(x:ℂ)‖) (hx' : ‖(x:ℂ)‖ ≤ 5 * (B.a:ℝ)) :
    InCore R x := by
  constructor
  · have : 10 * (B.a:ℝ) ≤ 1 := by exact_mod_cast B.small
    linarith [h.one_le]
  intro z hz
  by_cases hz' : z = 0
  · simpa [hz'] using hx
  linarith [B.clear z hz hz',
    norm_le_norm_add_const_of_dist_le (dist_comm z (x:ℂ)).le]

lemma anchor (h : JetGeometry B R) : InCore R B.anchor := by
  refine h.inCore _ ?_ ?_
  · change 1 / R ≤ ‖(B.a:ℂ)‖
    rw [B.norm_a, div_le_iff₀' h.pos]
    exact (by norm_num : (1:ℝ) ≤ 10).trans h.clear
  · change ‖(B.a:ℂ)‖ ≤ _
    rw [B.norm_a]
    linarith [B.pos_real]

lemma inCusp_near (h : JetGeometry B R) {z : ℂ} (hz : dist z B.a ≤ 1 / R) :
    z ∈ B.plane ∧ ‖z‖ < 2 * (B.a:ℝ) := by
  have hu : 1 / R < (B.a:ℝ) :=
    (div_lt_iff₀' h.pos).mpr ((by norm_num : (1:ℝ) < 10).trans_le h.clear)
  have hlo := norm_le_norm_add_const_of_dist_le (dist_comm (B.a:ℂ) z).le
  rw [B.norm_a] at hlo
  have hn : ‖z‖ < 2 * (B.a:ℝ) := by
    linarith [norm_le_norm_add_const_of_dist_le hz, B.norm_a]
  exact ⟨B.mem_plane (norm_pos_iff.mp (by linarith)) (by linarith [B.pos_real]), hn⟩

end JetGeometry

namespace FlatData

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

/-- Measurement complexity allowance at least 100. Uses short-loop matrix
growth at **all** radii; can be certified from data on finitely many loops.
-/
structure Complexity (C : FlatData T F) (B : ℕ) : Prop extends JetGeometry C.toBase B where
  dim : Fintype.card F + Fintype.card T ≤ B
  reader (i) : ‖C.R i‖ ≤ B
  loop {R n} {p : C.Loop} : Short R n p → ∀ i j, ‖(C.M p).val i j‖ ≤ (B:ℝ)^n

variable {C : FlatData T F} {B B' : ℕ}

lemma Complexity.mono (h : C.Complexity B) (hle : B ≤ B') : C.Complexity B' where
  toJetGeometry := h.toJetGeometry.mono (Nat.cast_le.mpr hle)
  dim := h.dim.trans hle
  reader i := (h.reader i).trans (Nat.cast_le.mpr hle)
  loop hp i j := (h.loop hp i j).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) _)

lemma Complexity.ge (h : C.Complexity B) : 100 ≤ B := by
  exact_mod_cast h.large

lemma Complexity.dimF (h : C.Complexity B) : Fintype.card F ≤ B :=
  (Nat.le_add_right ..).trans h.dim

lemma Complexity.dimT (h : C.Complexity B) : Fintype.card T ≤ B :=
  (Nat.le_add_left ..).trans h.dim

end FlatData

class ComplexityTheorem : Prop where
  finite {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    (C : Core T F) : ∃ B : ℕ, C.Complexity B

end OAI.NumberTheory.Transcendence.MumfordTate.L
