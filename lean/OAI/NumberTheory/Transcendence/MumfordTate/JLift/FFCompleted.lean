module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFModel

/-!
# Completed unramified coefficients

Isometric embedding into positive crystalline periods and into the annulus, compatible
with evaluations, Frobenius and Galois.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Arith.Local Deep

variable {p : ℕ} [Fact p.Prime]
local notation "K₀" => unram p
local notation "K̂" => completedUnram p
local notation "O" => integers ℂ_[p]
local notation "W" => integers K₀

namespace FF

variable {R S T : Type*} [NormedCommRing R] [NormedCommRing S] [NormedCommRing T]
variable [NormedAlgebra ℚ_[p] R] [NormedAlgebra ℚ_[p] S] [NormedAlgebra ℚ_[p] T]

lemma exists_extension [CompleteSpace T] (i : R →ₐ[ℚ_[p]] S) (hi : Isometry i)
    (hd : DenseRange i) (f : R →ₐ[ℚ_[p]] T) (cf : Continuous f) :
    ∃ g : S →ₐ[ℚ_[p]] T, Continuous g ∧ ∀ x, g (i x) = f x := by
  have uf := uniformContinuous_of_continuousAt_zero f cf.continuousAt
  let g := IsDenseInducing.extendRingHom (i := i.toRingHom) (f := f.toRingHom)
    hi.isUniformInducing hd uf
  have h (x) : g (i x) = f x :=
    (hi.isUniformInducing.isDenseInducing hd).extend_eq cf _
  exact ⟨{ g with commutes' := fun a => by change g _ = _; rw [← i.commutes, h, f.commutes] },
    (uniformContinuous_uniformly_extend hi.isUniformInducing hd uf).continuous, h⟩

end FF

private lemma completeUnram_extension {T : Type} [NormedCommRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    (f : K₀ →ₐ[ℚ_[p]] T) (hf : Isometry f) :
    ∃ g : K̂ →ₐ[ℚ_[p]] T, Isometry g ∧ ∀ x, g (algebraMap K₀ K̂ x) = f x := by
  have hi := algebraMap_isometry K₀ K̂
  have hd := denseRange_completed K₀
  obtain ⟨g,cg,h⟩ := FF.exists_extension (IsScalarTower.toAlgHom ℚ_[p] K₀ K̂)
    hi hd f hf.continuous
  refine ⟨g, Isometry.of_dist_eq (hd.induction_on₂ ?_ ?_), h⟩
  · exact isClosed_eq ((cg.comp continuous_fst).dist (cg.comp continuous_snd))
      (continuous_fst.dist continuous_snd)
  · simp only [IsScalarTower.toAlgHom_apply] at h
    intro a b
    rw [h,h,hf.dist_eq,hi.dist_eq]

namespace FF.Model

variable (M : Model p)

def ofCompleted : K̂ →ₐ[ℚ_[p]] M.A :=
  (completeUnram_extension _ M.scalar_isometry).choose

lemma ofCompleted_isometry : Isometry M.ofCompleted :=
  (completeUnram_extension _ M.scalar_isometry).choose_spec.1

lemma ofCompleted_unram (x) :
    M.ofCompleted (algebraMap K₀ K̂ x) = M.scalar x :=
  (completeUnram_extension _ M.scalar_isometry).choose_spec.2 x

lemma ofCompleted_act (g : GQp p) (x) :
    M.ofCompleted (g • x) = g • M.ofCompleted x := by
  refine (denseRange_completed K₀).induction_on x ?_ ?_
  · exact isClosed_eq (M.ofCompleted_isometry.continuous.comp (continuous_const_smul g))
      ((continuous_const_smul g).comp M.ofCompleted_isometry.continuous)
  · intro a
    rw [← algebraMap_completed_smul, ofCompleted_unram, ofCompleted_unram, scalar_act]

lemma hi_ofCompleted {g : GQp p} (hg : IsGeoFrob g p) (x) :
    M.hi (M.ofCompleted x) = M.lo (M.ofCompleted (g⁻¹ • x)) := by
  refine (denseRange_completed K₀).induction_on x ?_ ?_
  · exact isClosed_eq (M.continuous_hi.comp M.ofCompleted_isometry.continuous)
      (M.continuous_lo.comp (M.ofCompleted_isometry.continuous.comp (continuous_const_smul _)))
  · intro a
    rw [← algebraMap_completed_smul, ofCompleted_unram, ofCompleted_unram, hi_scalar _ hg]

lemma θ_ofCompleted (x) : M.θ (M.ofCompleted x) = algebraMap K̂ ℂ_[p] x := by
  refine (denseRange_completed K₀).induction_on x ?_ ?_
  · exact isClosed_eq (M.continuous_θ.comp M.ofCompleted_isometry.continuous)
      (algebraMap_isometry _ _).continuous
  · intro a
    rw [ofCompleted_unram, θ_scalar]
    rfl

end FF.Model

namespace Deep

namespace BT

lemma isometry_unram : Isometry (BT.unram ⊤ (algebraMap W O)) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  generalize x - y = x'
  by_cases hx : x' = 0
  · simp [hx]
  apply le_antisymm
  · obtain ⟨n,hn⟩ := unramNorm_unram p x' hx
    let c : ℚ_[p] := p ^ (-n)
    have hc : ‖c‖ = ‖x'‖ := by simp [c, hn]
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hc ▸ norm_ne_zero_iff.mpr hx)
    let u : W := ⟨c⁻¹ • x', by
      show ‖_‖ ≤ 1
      rw [norm_smul, norm_inv, hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
    conv_lhs => rw [show x' = c • (u : K₀) from (smul_inv_smul₀ hc0 _).symm]
    rw [map_smul, norm_smul, hc, unram_int]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_inc_le _)
  · have := norm_θ (L := ⊤) (by simp) (BT.unram ⊤ (algebraMap W O) x')
    rwa [← θ_pos, BPos.pos_unram, BDPlus.θ_unram, norm_algebraMap'] at this

variable (p) in
def ofCompleted : K̂ →ₐ[ℚ_[p]] BT p O ⊤ :=
  (completeUnram_extension _ isometry_unram).choose

variable (p) in
lemma ofCompleted_isometry : Isometry (ofCompleted p) :=
  (completeUnram_extension _ isometry_unram).choose_spec.1

lemma ofCompleted_unram (x) :
    ofCompleted p (algebraMap K₀ K̂ x) = BT.unram ⊤ (algebraMap W O) x :=
  (completeUnram_extension _ isometry_unram).choose_spec.2 x

lemma act_ofCompleted (g : GQp p) (x) :
    act g (ofCompleted p x) = ofCompleted p (g • x) := by
  refine (denseRange_completed K₀).induction_on x ?_ ?_
  · have ha : Continuous (fun x : BT p O ⊤ => act g x) :=
      (continuous_map (galInt g)).congr fun x => (act_def _ _).symm
    exact isClosed_eq (ha.comp (ofCompleted_isometry p).continuous)
      ((ofCompleted_isometry p).continuous.comp (continuous_const_smul g))
  · intro a
    rw [← algebraMap_completed_smul, ofCompleted_unram, ofCompleted_unram]
    apply BC.inj
    rw [← BC.act_inc, ← BC.unram_def, ← BC.unram_def, BC.act_unram]

lemma φ_ofCompleted {g : GQp p} (hg : IsGeoFrob g p) (x) :
    φ (ofCompleted p x) = ofCompleted p (g⁻¹ • x) := by
  refine (denseRange_completed K₀).induction_on x ?_ ?_
  · exact isClosed_eq (continuous_φ.comp (ofCompleted_isometry p).continuous)
      ((ofCompleted_isometry p).continuous.comp (continuous_const_smul _))
  · intro a
    rw [← algebraMap_completed_smul, ofCompleted_unram, ofCompleted_unram, φ_unram hg]

lemma θ_ofCompleted (h : 0 < (⊤ : ℕ∞)) (x) :
    θ h (ofCompleted p x) = algebraMap K̂ ℂ_[p] x := by
  refine (denseRange_completed K₀).induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_θ h).comp (ofCompleted_isometry p).continuous)
      (algebraMap_isometry _ _).continuous
  · intro a
    rw [ofCompleted_unram, ← θ_pos, BPos.pos_unram, BDPlus.θ_unram]
    rfl

end BT

namespace BC

variable (p) in
def ofCompleted : K̂ →ₐ[ℚ_[p]] BC p :=
  inc.comp (BT.ofCompleted p)

lemma ofCompleted_eq (x) : ofCompleted p x = inc (BT.ofCompleted p x) := by rfl

lemma ofCompleted_unram (x) : ofCompleted p (algebraMap K₀ K̂ x) = BC.unram p x := by
  rw [ofCompleted_eq, BT.ofCompleted_unram, BC.unram_def]

lemma act_ofCompleted (g : GQp p) (x) :
    act g (ofCompleted p x) = ofCompleted p (g • x) := by
  rw [ofCompleted_eq, ofCompleted_eq, act_inc, BT.act_ofCompleted]

lemma φ_ofCompleted {g : GQp p} (hg : IsGeoFrob g p) (x) :
    φ (ofCompleted p x) = ofCompleted p (g⁻¹ • x) := by
  rw [ofCompleted_eq, ofCompleted_eq, φ_inc, BT.φ_ofCompleted hg]

lemma θ_ofCompleted (x) :
    BD.θ p (ofCompleted p x) = algebraMap K̂ ℂ_[p] x := by
  rw [ofCompleted_eq, coe_inc, BT.toBD_def, BD.θ_inc, BT.θ_pos, BT.θ_ofCompleted]

end BC
end Deep

namespace FF.Model

variable (M : Model p)

lemma eval_ofCompleted (x) :
    M.eval (M.ofCompleted x) = BT.pos (BT.ofCompleted p x) := by
  refine BPos.proj_ext fun n => ?_
  rw [BT.proj_pos]
  refine (denseRange_completed K₀).induction_on x ?_ ?_
  · have hc : Continuous (BT.proj (p := p) (R := O) n) := by
      rw [BT.proj]
      exact BT.continuous_lower _
    exact isClosed_eq ((M.proj_continuous n).comp M.ofCompleted_isometry.continuous)
      (hc.comp (BT.ofCompleted_isometry p).continuous)
  · intro a
    rw [ofCompleted_unram, BT.ofCompleted_unram, eval_scalar,
        BDPlus.unram_pos, BT.proj_pos]

lemma toBD_ofCompleted (x) :
    M.toBD (M.ofCompleted x) = (BC.ofCompleted p x : BD p) := by
  rw [toBD_eq, eval_ofCompleted, BC.ofCompleted_eq, BC.coe_inc, BT.toBD_def]

end FF.Model
end OAI.NumberTheory.Transcendence
