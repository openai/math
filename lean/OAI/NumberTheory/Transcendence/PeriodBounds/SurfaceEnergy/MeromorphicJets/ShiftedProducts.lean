module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ShiftedTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Recenter

/-!
# Combine shifts and multiplexing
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

lemma swivel_past (U : ι → Matrix ρ ρ ℂ) {A : Matrix (ι × Fin m) (ι × Fin l) ℂ}
    (h : ∀ i j, i.1 ≠ j.1 → A i j = 0) :
    swivel U m * (Iρ ⊗ₖ A) = (Iρ ⊗ₖ A) * swivel U l := by
  ext ⟨r,i⟩ ⟨s,j⟩
  rw [swivel_bundle,weave_mul]
  simp only [swivel,Matrix.of_apply,mul_ite,mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  obtain e|e := eq_or_ne i.1 j.1
  · rw [e,mul_comm]
  · rw [h i j e,mul_zero,zero_mul]

omit [Fintype ι] in
lemma skid_off (z : ℂ) (i : ι × Fin m) (j : ι × Fin n) (h : i.1 ≠ j.1) :
    skid ι z m n i j = 0 := by simp [skid,Matrix.kroneckerMap_apply,h]

lemma flood_eq
    (X : Matrix (ι × Fin l) (ι × Fin l) ℂ)
    (Y : Matrix (ι × Fin m) (ι × Fin m) ℂ)
    (Z : Matrix (ι × Fin n) (ι × Fin n) ℂ)
    (η δ : ℂ) (U W : ι → Matrix ρ ρ ℂ) :
    (Iρ ⊗ₖ Y) * swivel W m *
      (Iρ ⊗ₖ (skid ι η m n * Z * (skid ι δ l n).transpose)) * swivel U l * (Iρ ⊗ₖ X) =
    (Iρ ⊗ₖ (Y * skid ι η m n)) * swivel W n *
      (Iρ ⊗ₖ Z) * swivel U n * (Iρ ⊗ₖ ((skid ι δ l n).transpose * X)) := by
  have k {a b c : Type} [Fintype b] (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
      Iρ ⊗ₖ (A*B) = (Iρ ⊗ₖ A) * (Iρ ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [k,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (swivel W m), swivel_past _ (skid_off _),
    ← Matrix.mul_assoc (swivel U n),
    swivel_past U (A := (skid ι δ l n).transpose) (fun i j h => skid_off _ _ _ h.symm)]
  simp only [Matrix.mul_assoc]

/-- Transmission across two families of disks. Even allowing divisor
support on these disks, as long as the local behavior at moved centers
is specified as usual. -/
lemma Sound.sluices [CompactSpace S] (H : Sound s P)
    {D : S → ℕ} (hD : (Function.support D).Finite) : s.UniformJetFactorization P D := by
  obtain ⟨M⟩ := H.shutter
  obtain ⟨F,e⟩ := M.hem hD
  obtain ⟨c,hc⟩ := M.cost
  refine ⟨Module.finrank ℂ (s.line.twist F).globals, fun ε hε => ?_⟩
  obtain ⟨r,hr,ev⟩ := H.skew (o := Sum.inr) (t := Sum.inl)
    (fun _ _ => by simp) (K := ε⁻¹) (by positivity)
  have hε' : 0 < ε/3 := by positivity
  refine ⟨min r (min (exp M.b - 1) (ε/3)), lt_min hr.1
    (lt_min (sub_pos.mpr (Real.one_lt_exp_iff.mpr M.pos)) hε'), ?_⟩
  filter_upwards [ev,pay_card ι hε', pay_constant hε' c]
    with n hn pay pc σ _ _ U V W hW m l hl hm δ η hδ hη T hT
  simp only [le_min_iff] at hη hδ
  obtain ⟨E,hE,eq⟩ := hn η δ hη.1 hδ.1 m l hm hl
  have block : s.cross P Sum.inr Sum.inl 0 0 n n = s.block P n n :=
    Matrix.ext fun _ _ => H.bar_zero ..
  have rank := M.weave (hδ.1.trans hr.2) (hη.1.trans hr.2) e hT hW
  rw [Seed.sweep,eq,block, flood_eq] at rank
  refine ⟨_,_,_,?_,?_,hE,rank⟩
  · exact ((skid_cost hδ.2.2 l le_rfl).transpose.mul (hc δ hδ.2.1 l).1).mono
      (by linarith only [pc,pay l (by omega)])
  · exact ((hc η hη.2.1 m).2.mul (skid_cost hη.2.2 m le_rfl)).mono
      (by linarith only [pc,pay m (by omega)])

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
