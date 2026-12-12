module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.FracTools
public import OAI.NumberTheory.Transcendence.MumfordTate.F.Frame
import OAI.NumberTheory.Transcendence.MumfordTate.F.Interpolate

/-!
# The initial cloud of torsion labels

We need a cloud in the `TwoStep` protocol which

1. interpolates with offsets whose jets vanish, and
2. consists of labels specially adapted ℓ-adically.

Here we construct the ℓ-adic label lifts as well as their tiny
fractional rational lifts interpolating on jets.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.F
open Matrix Polynomial

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]

private lemma scalar_cloud {α : ℂ} (ha : IsIntegral ℚ_[ℓ] α)
    {g : ℚ_[ℓ][X]} (hg : aeval α g ≠ 0)
    {d n : ℕ} (hd : d = (minpoly ℚ_[ℓ] α).natDegree)
    (hn : g.natDegree + d ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∃ C, 0 < C ∧ ∀ N, ∃ (y : Fin (scale ℓ d N) → Fin n → ℚ)
      (z : Fin (scale ℓ d N) → Fin n → ℚ_[ℓ]),
      (∀ i, g ∣ packed (z i)) ∧
      (∀ i, ‖z i‖ ≤ C * (ℓ.val : ℝ)^N) ∧
      (∀ i, Lift ℓ (z i) (y i)) ∧
      (∀ i, ‖y i‖ ≤ ε) ∧
      Function.Injective
        (fun i => eval α (packed (algebraMap ℚ ℂ ∘ y i))) := by
  obtain ⟨f,hf,hi⟩ := exists_scalar_map ha hg hd hn
  have hd0 := hd.symm ▸ minpoly.natDegree_pos ha
  have hn0 : 0 < n := by omega
  let test := (aeval α).toLinearMap ∘ₗ (packed (K := ℚ_[ℓ]) (n := n))
  obtain ⟨C,hC,H⟩ := pack_test hd0 f test hi he
  refine ⟨C,hC,fun N => ?_⟩
  obtain ⟨y,z,hz,h1,h2,h3,h4⟩ := H N
  refine ⟨y,z,?_,h1,h2,h3,?_⟩
  · exact fun i => let ⟨x,hx⟩ := hz i; hx ▸ hf x
  · simpa [test, ← map_packed hn0, eval_map_algebraMap, aeval_map_algebraMap] using h4

namespace Frame

variable {T r : Type} [Fintype T] [DecidableEq T] [Fintype r] [DecidableEq r]
variable (R : Frame T r ℚ) {s n k : ℕ}

private lemma draw_map_action {K : Type} [Field K] (j : ℚ →+* K)
    (m : ℚ[X]) (c : ℚ) (hn : 0 < n) (x : Axis r × Fin n → K) :
    ((c • R.draw s n m).map j) *ᵥ x =
      j c • ((R.base j).draw s n (m.map j) *ᵥ x) := by
  rw [Matrix.map_smulₛₗ _ j c (fun _ => _root_.map_mul ..),
    draw_map R j m hn, smul_mulVec]

private lemma seeds_rational {α : ℂ} (ha : IsIntegral ℚ α)
    (hn : 0 < n) (hs : Fintype.card r * (minpoly ℚ α).natDegree + n ≤ s)
    {y : Fin k → Fin n → ℚ}
    (hy : Function.Injective (fun i => eval α (packed (algebraMap ℚ ℂ ∘ y i))))
    {c : ℚ} (hc : c ≠ 0) :
    (R.base (algebraMap ℚ ℂ)).Seeds α (fun u =>
      algebraMap ℚ ℂ ∘ ((c • R.draw s n (minpoly ℚ α)) *ᵥ pathVec y u)) := by
  have eq {A B : Type} [Fintype B] (M : Matrix A B ℚ) (v : B → ℚ) :
      algebraMap ℚ ℂ ∘ (M *ᵥ v) = M.map (algebraMap ℚ ℂ) *ᵥ (algebraMap ℚ ℂ ∘ v) :=
    funext ((algebraMap ℚ ℂ).map_mulVec M v)
  simp_rw [eq, draw_map_action R _ _ _ hn]
  refine (seeds_draw _ ?_ ?_ hn ?_ _ hy).smul ((_root_.map_ne_zero _).mpr hc)
  · rw [IsRoot.def, eval_map_algebraMap, minpoly.aeval]
  · rw [derivative_map, eval_map_algebraMap]
    exact (minpoly.irreducible ha).separable.aeval_derivative_ne_zero (minpoly.aeval ..)
  · simpa using hs

omit [DecidableEq r] in
private lemma norm_path {K : Type} [NormedField K] {B : ℝ}
    {y : Fin k → Fin n → K} (hb : 0 ≤ B) (hy : ∀ i, ‖y i‖ ≤ B) (u : Paths r k) :
    ‖pathVec y u‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hb).mpr fun bi => (norm_le_pi_norm (y (u bi.1)) bi.2).trans (hy (u bi.1))

open scoped Matrix.Norms.Operator

private lemma seeds_fraction {α : ℂ} (ha : IsIntegral ℚ α)
    {g : ℚ_[ℓ][X]} (hg : aeval α g ≠ 0)
    {d : ℕ} (hd : d = (minpoly ℚ_[ℓ] α).natDegree)
    (hn : g.natDegree + d ≤ n)
    (hs : Fintype.card r * (minpoly ℚ α).natDegree + n ≤ s) :
    ∃ C, 0 < C ∧ ∀ N,
      ∃ (x : Paths r (scale ℓ d N) → T × Fin s → ℚ_[ℓ])
        (w : Paths r (scale ℓ d N) → T × Fin s → ℚ),
        (∀ i, (R.base (algebraMap ℚ ℚ_[ℓ])).Adapted g (x i)) ∧
        (∀ i, ‖x i‖ ≤ C * (ℓ.val : ℝ)^N) ∧
        (∀ i, Lift ℓ (x i) (w i)) ∧
        (∀ i, ‖w i‖ ≤ 1) ∧
        (R.base (algebraMap ℚ ℂ)).Seeds α (fun i => algebraMap ℚ ℂ ∘ w i) := by
  have ha' := ha.tower_top (A := ℚ_[ℓ])
  have hd' := hd.symm ▸ minpoly.natDegree_pos ha'
  have hn' : 0 < n := by omega
  let m := minpoly ℚ α
  obtain ⟨c,hc,B,hB⟩ := clear_mat (R.draw s n m)
  let A := c • R.draw s n m
  let F := A.map (algebraMap ℚ ℚ_[ℓ])
  obtain ⟨D,hD,H⟩ := bound_loc F.mulVecLin
  have hp : 0 < ‖A‖ + 1 := by positivity
  obtain ⟨C,hC,h⟩ := scalar_cloud ha' hg hd hn (inv_pos.mpr hp)
  refine ⟨D*C, mul_pos hD hC, fun N => ?_⟩
  obtain ⟨y,z,hz,hzn,hl,hy,hi⟩ := h N
  refine ⟨fun i => F *ᵥ pathVec z i, fun i => A *ᵥ pathVec y i,
    fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, seeds_rational R ha hn' hs hi hc⟩
  · dsimp only [F,A,m]
    rw [draw_map_action R _ _ _ hn']
    apply Adapted.smul
    exact adapted_draw _ _ _ hn' (by simpa using hs) (fun a => hz (i a))
  · rw [mul_assoc]
    exact (H _).trans (mul_le_mul_of_nonneg_left (norm_path (by positivity) hzn i) hD.le)
  · refine Lift.mat ?_ A B hB
    exact funext fun aj => congrFun (hl (i aj.1)) aj.2
  · refine (linfty_opNorm_mulVec ..).trans (le_trans (mul_le_mul
      (le_add_of_nonneg_right zero_le_one) (norm_path (by positivity) hy i)
      (norm_nonneg _) hp.le) ?_)
    exact (mul_inv_cancel₀ hp.ne').le

open L

/-- An initial cloud for all scales in our sequence, provided we have
enough slots (chosen in terms of the global degree bound). -/
public theorem good_fraction {α : ℂ} (ha : IsIntegral ℚ α)
    {g : ℚ_[ℓ][X]} (hg : aeval α g ≠ 0) (hg' : g.natDegree ≤ Fintype.card r)
    {d D : ℕ} (hd : d = (minpoly ℚ_[ℓ] α).natDegree)
    (hD : (minpoly ℚ α).natDegree ≤ D)
    (hs : Fintype.card r * D + (Fintype.card r + D) ≤ s)
    {S : Frame T r ℂ} {P : GL T ℂ} {Q : GL r ℂ}
    (h : (R.base (algebraMap ℚ ℂ)).Passes S P Q)
    {Λ : Matrix (T × Fin s) (T × Fin s) ℂ} (hΛ : Λ.mulVecLin.range = (S.jet α).ker)
    {H : ℝ} (hH : 1 ≤ H) :
    ∃ C, 0 < C ∧ ∀ N,
      ∃ (I : Type) (_ : Fintype I) (x : I → T × Fin s → ℚ_[ℓ]) (b : ℝ),
        (∀ i, (R.base (algebraMap ℚ ℚ_[ℓ])).Adapted g (x i)) ∧
        (∀ i, ‖x i‖ ≤ C * (ℓ.val : ℝ)^N) ∧
        Fintype.card I ≤ scale ℓ d N ^ Fintype.card (T × Fin s) ∧
        Good (across s P) H 0 (scale ℓ d N) (fun i => frac ℓ (x i)) Λ b := by
  have hd' : d ≤ (minpoly ℚ α).natDegree := by
    rw [hd]
    simpa using natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower ℚ ℚ_[ℓ] α)
      ((minpoly.monic ha).map _).ne_zero
  have hs' : Fintype.card r * (minpoly ℚ α).natDegree +
      (Fintype.card r + D) ≤ s := (Nat.add_le_add_right (Nat.mul_le_mul_left _ hD) _).trans hs
  obtain ⟨C,hC,hh⟩ := seeds_fraction R ha hg hd (by omega) hs'
  refine ⟨C,hC,fun N => ?_⟩
  obtain ⟨x,w,hA,hx,hl,hw,hseed⟩ := hh N
  have hl' (i j) : IsLift H 0 (frac ℓ (x i) j) (w i j) :=
    IsLift.of_exact ((norm_le_pi_norm _ _).trans ((hw i).trans hH)) (congrFun (hl i) j)
  obtain ⟨U, inst, π, b, hcard, hgood⟩ :=
    Seeds.good hseed hl' h hΛ (by omega) (scale_pos ..)
  exact ⟨U, inst, x ∘ π, b, fun _ => hA _, fun _ => hx _, hcard, hgood⟩

end Frame
end OAI.NumberTheory.Transcendence.MumfordTate.F
