module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ExtensionRank

/-!
# Multiplexed transmission at moved centers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open MatrixApprox
open Line
open Real (exp log)

variable [IsSurface S] {x : S} {z : ℂ}
variable {L : Line S} {f g h : S → ℂ}
variable {ι : Type} {P : ι ⊕ ι → Port S} {s : Seed S (ι ⊕ ι)}
variable {δ η : ℂ} {m n l : ℕ}

open scoped Kronecker

variable [Fintype ι] [DecidableEq ι]
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

local notation "Iρ" => (1 : Matrix ρ ρ ℂ)

variable {U V W : ι → Matrix ρ ρ ℂ}
variable {T : Matrix (ρ × Fin m) (ρ × Fin l) ℂ}

omit [DecidableEq ρ] in
lemma swivel_action {a : Type} (U : ι → Matrix ρ ρ ℂ) (X : Matrix (ρ × ι × Fin l) a ℂ)
    (r : ρ) (i : ι × Fin l) (b : a) :
    (swivel U l * X) (r,i) b = ∑ t, U i.1 r t * X (t,i) b := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [swivel,ite_mul]

lemma swivel_bundle (U : ι → Matrix ρ ρ ℂ)
    (X : Matrix (ι × Fin m) (ι × Fin l) ℂ)
    (r : ρ) (i : ι × Fin m) (a : ρ) (k : ι × Fin l) :
    (swivel U m * (Iρ ⊗ₖ X)) (r,i) (a,k) = U i.1 r a * X i k := by
  rw [swivel_action]
  simp [Matrix.kroneckerMap_apply,Matrix.one_apply,ite_mul,mul_ite]

lemma swivel_cancel (h : ∀ i, W i * V i = 1) (n : ℕ) :
    swivel W n * swivel V n = 1 := by
  ext ⟨r,i⟩ ⟨s,j⟩
  rw [swivel_action]
  by_cases e : i = j
  · subst j
    simpa [swivel,Matrix.mul_apply,Matrix.one_apply] using congrFun (congrFun (h i.1) r) s
  simp [swivel,e]

lemma lock_batch (U : ι → Matrix ρ ρ ℂ)
    (X : Matrix (ι × Fin m) (ι × Fin m) ℂ)
    (r : ρ) (i : ι × Fin m) (a : ρ) (k : ι × Fin l) :
    (swivel U m * (Iρ ⊗ₖ X) * batch ι T) (r,i) (a,k) =
      ∑ b, X i (k.1,b) * ∑ t, U i.1 r t * T (t,b) (a,k.2) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  simp [swivel_bundle,batch,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

namespace SpatialRestriction

variable (M : SpatialRestriction s P) {D : S → ℕ} {E : Divs S}

structure GluingData (D : S → ℕ) (E : Divs S) : Prop where
  nn x : 0 ≤ E x
  low j x : s.line.Low (M.arm j) x (D x - E x)

lemma hem [CompactSpace S] (h : (Function.support D).Finite) : ∃ E, M.GluingData D E := by
  let d := Function.support D ∪ ⋃ j, {x | ¬s.line.Regular (M.arm j) x}
  have hf : d.Finite := h.union (finite_iUnion fun j => finite_bad (M.mero j))
  have e (x : S) : ∃ k : ℤ, 0 ≤ k ∧
      (∀ j, s.line.Low (M.arm j) x (D x - k)) ∧ (k ≠ 0 → x ∈ d) := by
    by_cases hx : x ∈ d
    · obtain ⟨k,hk,hh⟩ : ∃ k, 0 ≤ k ∧ ∀ j, s.line.Low (M.arm j) x (D x - k) := by
        apply Eventually.exists (f := atTop)
        refine (eventually_ge_atTop (0 : ℤ)).and (eventually_all.mpr fun j => ?_)
        obtain ⟨n,hn⟩ := (M.mero j x).low
        exact (eventually_ge_atTop (D x - n)).mono fun k hk => hn.mono (by omega)
      exact ⟨k,hk,hh,fun _ => hx⟩
    · simp [d] at hx
      exact ⟨0, le_rfl, fun j => by simpa [hx.1] using (hx.2 j).safe, False.elim ∘ (· rfl)⟩
  choose k hk hlow hmem using e
  exact ⟨Finsupp.ofSupportFinite k (hf.subset fun x hx => hmem x hx),
    hk,fun j x => hlow x j⟩

include M
lemma sound : Sound s P := M.H.base M.pos.le

lemma arm_reg (hz : ‖z‖ ≤ 1) (j i) : s.line.Regular (M.arm j) (place (P i) z) :=
  M.reg _ _ _ ((P i).disk_subset_add M.pos.le (placeUnit _ hz))

lemma bundle_cf (hz : ‖z‖ ≤ 1) (i k : ι × Fin l) :
    M.bundle z l i k =
      s.MC P (.inl i.1) z ((i.2.rev.val : ℤ) - k.2.val) (M.arm k.1) := by
  have hr := M.arm_reg hz k.1 (.inl i.1)
  rw [bundle, Matrix.submatrix_apply, jetMat_apply]
  simp only [Prod.map_fst, Prod.map_snd,id_eq]
  split
  · rw [← Nat.cast_sub ‹_›, M.sound.read_word hz hr]; rfl
  · exact (hr.safe.zero (M.sound.ch _ hz) (M.sound.fr _ hz) (by omega)).symm

lemma thread (hδ : ‖δ‖ ≤ 1) (hη : ‖η‖ ≤ 1) (e : M.GluingData D E)
    (h : MovingCenters P D δ η U V T) (r a : ρ) (k : ι × Fin l) :
    ∃ f, Weft s P E δ η
      (fun i => (swivel U l * (Iρ ⊗ₖ M.bundle δ l)) (r,i) (a,k))
      (fun i => (swivel V m * (Iρ ⊗ₖ M.lock η m) * batch ι T) (r,i) (a,k)) f := by
  obtain ⟨f,away,left,right⟩ := h r a k.2
  have input i := M.sound.input hδ (left i) (M.arm_reg hδ k.1 _)
  refine ⟨f * M.arm k.1,fun x hx =>
    ((away x hx).low.mul (e.low _ x)).mono (by omega), fun i => (input i).1,fun i => ?_,fun i => ?_⟩
  · rw [swivel_bundle, bundle_cf M hδ, (input i.1).2]
  · rw [lock_batch, M.sound.output hη (right i.1).1 (M.arm_reg hη _ _),
      coeff_mul_jet m i.2]
    exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) ((right i.1).2 _)

lemma weave [CompactSpace S] (hδ : ‖δ‖ ≤ 1) (hη : ‖η‖ ≤ 1) (e : M.GluingData D E)
    (h : MovingCenters P D δ η U V T) (hw : ∀ i, W i * V i = 1) :
    (batch ι T - (Iρ ⊗ₖ M.unlock η m) * swivel W m *
      (Iρ ⊗ₖ s.sweep P η δ m l) * swivel U l * (Iρ ⊗ₖ M.bundle δ l)).rank ≤
        Module.finrank ℂ (s.line.twist E).globals * Fintype.card ρ := by
  have h₁ := M.sound.warp e.nn hδ hη _ _
    (fun r (a : ρ × ι × Fin l) => M.thread hδ hη e h r a.1 a.2)
  have h₂ := (Matrix.rank_mul_le_right ((Iρ ⊗ₖ M.unlock η m) * swivel W m) _).trans h₁
  rw [Matrix.mul_sub, ← Matrix.mul_assoc _ _ (batch ι T),
    Matrix.mul_assoc (Iρ ⊗ₖ _), ← Matrix.mul_assoc (swivel W m),
    swivel_cancel hw, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
    M.unlock_lock hη, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul] at h₂
  simpa only [Matrix.mul_assoc] using h₂

end SpatialRestriction

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
