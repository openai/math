module
import OAI.NumberTheory.Langlands.Price.CompareBasic
public import OAI.NumberTheory.Langlands.Price.InitialAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Hub.Radial
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.BenchNear

/-! # East prices on a family of strips -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open Probe Lab Filter
variable {ι : Type}

lemma at_end (s : Stencil Unit ι) (z : ℂ) :
    s.route (pt z) = z • rc (qr (s.dir ())) - rc (qr s.origin) := by
  have e : pt z = z • rc (qr (Euler.axis ())) := by
    ext1 i
    cases i
    simp [pt,Euler.axis]
  rw [Stencil.route_apply, e,map_smul,cx_rc,rx_qr,Stencil.mat_axis]

lemma radial_price (s : Stencil Unit ι) (h : ℚ) :
    s.route (pt (Plate.z h)) =
      Hub.ray h (qr (s.dir ())) + rc (-qr s.origin) := by
  rw [at_end, map_neg, sub_eq_add_neg]
  congr 1
  ext i
  simp [Hub.ray,Plate.z,ic]
  ring





abbrev east (h : ℝ) (q : ι → ℚ) (n : ℕ) :=
  Hub.ray h (qr (n • q))

lemma east_close [Price.InitialAPI] {L : Lab ι} {C : TriCat} {P : L.Chart C} {d}
    (b : P.Bench d) {h : ℝ} (hh : 0 < h) {q} (pos : L.Pos (qr q)) (x : ι → ℝ)
    {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ n in atTop, L.Pos (qr (n • q)) ∧ east h q n + rc x ∈ L.tube ∧
      (P.price (east h q n + rc x)).Close (P.price (east h q n)) ε := by
  obtain ⟨k,_,u⟩ := pos.exists_fits x
  obtain ⟨s,s0,le⟩ : ∃ s : ℝ, 0 < s ∧ 4*d*s ≤ ε :=
    ⟨ε/(4*d+1), by positivity, by field_simp; linarith⟩
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (k/(s*h)))] with n np big
  have p : L.Pos (qr (n • q)) := by
    rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
    exact pos.smul (by positivity)
  have m := Hub.ray_mem_tube p hh
  refine ⟨p,?_,(b.ride_real m s0 ?_).2.symm.mono le⟩
  · simpa [east,Lab.mem_tube] using m
  · rw [Hub.im_ray,map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, ← mul_smul]
    exact u.mono (pos.nn.le_smul (by
      rw [div_le_iff₀' (mul_pos s0 hh)] at big
      simpa [mul_assoc] using big))

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
