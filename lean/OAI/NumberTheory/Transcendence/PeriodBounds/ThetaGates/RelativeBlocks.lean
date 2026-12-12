module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CostLabels

/-!
# Relative theta blocks

Relative matrices stay bounded on compacta off half-lattice,
even as frequency approaches zero: the adjugate numerator
also goes to zero, Lipschitz-fast by analyticity, and we can
rechoose half-lifts. Cf. *Arithmetic estimates* F11 proof via row subtraction.
-/

@[expose] public section
noncomputable section

open Metric Set Filter
open scoped UpperHalfPlane Matrix Matrix.Norms.Elementwise

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

/-- Common z-dependence in the determinant of nonzero-frequency blocks -/
def thetaNormalization (τ : ℍ) (z : ℂ) := shell τ z / theta τ z ^ 4

lemma cuff_ne {τ z} (hz : z ∉ seeds τ) : thetaNormalization τ z ≠ 0 :=
  div_ne_zero ((shell_zero ..).not.mpr hz) (pow_ne_zero _ (theta_ne hz))

namespace RelativeThetaMatrix

def side (τ : ℍ) (z : ℂ) (w : Plane ℝ) (U : Mat Bool) :=
  Matrix.of (rawZ τ z w) * U

def spindle (τ : ℍ) (z y : ℂ) (w : Plane ℝ) (U : Mat Bool) : Mat Bool :=
  (ModularForm.eta τ ^ 3 * thetaNormalization τ z)⁻¹ •
    ((side τ z w U).adjugate * side τ y w U)

open MatrixAnalytic ModularForm

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {t : X → ℍ} {z y : X → ℂ} {v : X → Plane ℝ} {u : X → Mat Bool}

lemma side_an (ht : AnalyticAt ℝ (fun a => (t a:ℂ)) x) (hz : AnalyticAt ℝ z x)
    (nv : ∀ i, AnalyticAt ℝ (fun a => (v a i : ℂ)) x) (hu : AnalyticAt ℝ u x)
    (nz : z x ∉ seeds (t x)) :
    AnalyticAt ℝ (fun a => side (t a) (z a) (v a) (u a)) x := by
  unfold side
  refine AnalyticAt.matrix_mul (analyticAt_matrix_iff.mpr (fun i j => ?_)) hu
  simp only [Matrix.of_apply, rawZ, Z]
  exact (analytic_e (by fun_prop)).mul
    (((analytic_eta ht).mul (analytic_even _ ht (by fun_prop))).div
      ((analytic_theta ht hz).pow _) (pow_ne_zero _ (theta_ne nz)))

lemma spindle_an (ht : AnalyticAt ℝ (fun a => (t a:ℂ)) x)
    (hz : AnalyticAt ℝ z x) (hy : AnalyticAt ℝ y x)
    (hv : AnalyticAt ℝ v x) (hu : AnalyticAt ℝ u x)
    (nz : z x ∉ seeds (t x)) (ny : y x ∉ seeds (t x)) :
    AnalyticAt ℝ (fun a => spindle (t a) (z a) (y a) (v a) (u a)) x := by
  have nv (i) : AnalyticAt ℝ (fun a => (v a i : ℂ)) x :=
    (Complex.ofRealCLM.analyticAt _).comp
      (((ContinuousLinearMap.proj i : Plane ℝ →L[ℝ] ℝ).analyticAt _).comp hv)
  unfold spindle
  refine AnalyticAt.fun_smul ?_ ((side_an ht hz nv hu nz).matrix_adjugate.matrix_mul
    (side_an ht hy nv hu ny))
  refine (((analytic_eta ht).pow _).mul ?_).inv
    (mul_ne_zero (pow_ne_zero _ (eta_ne _)) (cuff_ne nz))
  exact (analytic_theta ht (by fun_prop)).div
    ((analytic_theta ht hz).pow _) (pow_ne_zero _ (theta_ne nz))

end

lemma side_zero (τ z U j) :
    side τ z 0 U false j = side τ z 0 U true j := by
  simp [side,Matrix.mul_apply,rawZ,Z]

lemma spindle_zero (τ z y U) : spindle τ z y 0 U = 0 := by
  unfold spindle
  suffices (side τ z 0 U).adjugate * side τ y 0 U = 0 by rw [this,smul_zero]
  ext i j : 1
  cases i <;>
    simp [Matrix.mul_apply,Matrix.adjugate_apply,det_bool,Matrix.updateRow_apply,side_zero]

lemma spindle_bound {K : Set (ℍ × ℂ × ℂ)} (hK : IsCompact K)
    (h : ∀ τ z y, (τ,z,y) ∈ K → z ∉ seeds τ ∧ y ∉ seeds τ) :
    ∃ C, 0 ≤ C ∧ ∀ τ z y, (τ,z,y) ∈ K → ∀ w U,
      ‖w‖ ≤ 1 → ‖U‖ ≤ 1 → ‖spindle τ z y w U‖ ≤ C * ‖w‖ := by
  let S := (fun p => ((p.1:ℂ),p.2)) '' K
  have c := (show IsCompact S from hK.image (by fun_prop)).prod
    ((isCompact_closedBall (0:Plane ℝ) 1).prod (isCompact_closedBall (0:Mat Bool) 1))
  let F := fun p : (ℂ × ℂ × ℂ) × Plane ℝ × Mat Bool =>
    spindle (UpperHalfPlane.ofComplex p.1.1) p.1.2.1 p.1.2.2 p.2.1 p.2.2
  obtain ⟨C,l⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := F) c (by
    rintro ⟨_,w,U⟩ ⟨⟨⟨τ,z,y⟩,m,rfl⟩,_⟩
    obtain ⟨nz,ny⟩ := h _ _ _ m
    have a : AnalyticAt ℝ F (((τ:ℂ),z,y),w,U) := by
      have f : AnalyticAt ℝ (fun p => p.1.1) (((τ:ℂ),z,y),w,U) := ContDiffAt.analyticAt (by fun_prop)
      refine spindle_an ?_ ?_ ?_ ?_ ?_ (by simpa) (by simpa)
      · exact (analytic_coe_ofComplex τ).restrictScalars.comp_of_eq f rfl
      all_goals exact ContDiffAt.analyticAt (by fun_prop)
    obtain ⟨_,_,g,L⟩ := a.contDiffAt.exists_lipschitzOnWith
    exact ⟨_,_,mem_nhdsWithin_of_mem_nhds g,L⟩)
  refine ⟨C,C.2,fun τ z y m w U hw hU => ?_⟩
  have s : ((τ:ℂ),z,y) ∈ S := ⟨_,m,rfl⟩
  have m' (x : Plane ℝ) (hx : ‖x‖ ≤ 1) :
      (((τ:ℂ),z,y),x,U) ∈ S ×ˢ closedBall 0 1 ×ˢ closedBall 0 1 := by
    simp [s,hx,hU]
  simpa [F,Prod.dist_eq,spindle_zero] using l.dist_le_mul _ (m' _ hw) _ (m' 0 (by simp))

lemma little (l : Level) : ∃ w : l.Half, ∀ p, ‖w.val p‖ = gap (frac p) / 2 := by
  choose t e using fun p : l.A => gap_attains (frac p)
  refine ⟨⟨fun p => (2:ℝ)⁻¹ • (frac p - inc (t p)), fun p _ => ⟨-t p, ?_⟩⟩, fun p => ?_⟩
  · rw [inc_neg,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
    abel
  · dsimp
    rw [norm_smul,e,dist_eq_norm]
    norm_num
    ring

lemma sides (l : Level) (w : l.Half) {p} (hp : p ≠ 0) :
    ∃ v U,
      ‖v‖ = gap ((2:ℝ) • w.val p)/2 ∧ ‖U‖ ≤ 1 ∧
      ∀ τ z, l.old τ w p z = side τ z v U := by
  obtain ⟨w',e⟩ := little l
  obtain ⟨U,m,h⟩ := l.change_half w' w p
  refine ⟨w'.val p,U,by rw [e,l.half_gap w hp],?_,fun τ z => ?_⟩
  · exact (Matrix.norm_le_iff zero_le_one).mpr (entry_norm_bound_of_unitary m.1)
  · obtain ⟨u,rfl⟩ : z ∈ range (Z τ) := (basis τ).surjective z
    rw [Level.old_Z,h,← Level.old_Z,Level.old, ite_eq_right hp]
    rfl

lemma transfer {K : Set (ℍ × ℂ × ℂ)} (hK : IsCompact K)
    (h : ∀ τ z y, (τ,z,y) ∈ K → z ∉ seeds τ ∧ y ∉ seeds τ) :
    ∃ C, 1 ≤ C ∧ ∀ τ z y, (τ,z,y) ∈ K → ∀ (l : Level) (w : l.Half) (p),
      ‖(l.old τ w p z)⁻¹ * l.old τ w p y‖ ≤ C := by
  obtain ⟨L,n,r⟩ := spindle_bound hK h
  obtain ⟨C,_,s⟩ := chop (hK.image continuous_fst)
  refine ⟨_,le_max_left 1 (L * Real.exp C),fun τ z y m l w p => ?_⟩
  rcases eq_or_ne p 0 with rfl|hp
  · refine le_max_of_le_left ?_
    simp [Level.old_zero]
  obtain ⟨v,U,e,u,a⟩ := sides l w hp
  let d := (2:ℝ) • w.val p
  have id : (l.old τ w p z)⁻¹ * l.old τ w p y =
      (oddNorm τ d)⁻¹ • spindle τ z y v U := by
    rw [Matrix.inv_def,l.old_det _ _ hp,a,a,smul_mul_assoc,Ring.inverse_eq_inv,
      Level.band,spindle,smul_smul,thetaNormalization]
    dsimp only [d]
    congr 1
    ring
  have k := (s τ ⟨_,m,rfl⟩).lower d
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at k
  have pos : 0 < ‖oddNorm τ d‖ := norm_pos_iff.mpr ((odd_ne_iff ..).mpr (l.half_miss w hp))
  refine le_max_of_le_right ?_
  rw [id,norm_smul,norm_inv,inv_mul_le_iff₀ pos,mul_comm _ (L * _),mul_assoc]
  refine (r τ z y m v U (by linarith [gap_le_half d]) u).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v]) n

end RelativeThetaMatrix
end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
