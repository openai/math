module
public import OAI.NumberTheory.RankCircuits.EC.Detector
public import OAI.NumberTheory.RankCircuits.Freeze.Keys

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open EC

namespace EC.Job.Detector

variable {E : Env} (J : Job E)

lemma mon_exact (i : Weight (deg J)) (g : ℂ ≃+* ℂ) (y : E.Match g) :
    g (E.T.mon (deg J) i (E.first y) / E.T.X (J.d • E.first y)) =
      E.T.mon (deg J) i (E.second y) / E.T.X (J.d • E.second y) := by
  rw [map_div₀,E.mon_ratio,←map_nsmul,E.X_ratio,map_nsmul,E.ratio_nsmul,
    ←pow_mul,mul_comm (J.d ^ 2) 2]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (E.ratio_ne y))

variable (S : Subring (J.Gal → J.K))
  (k : ∀ a : J.K, (∀ v : FinEmb J.K E.ell, ‖v a‖ ≤ 1) →
    (fun _ => a) ∈ S ∧ (fun σ => σ.symm a) ∈ S)

include k

lemma lift_drift (x : Grid J.d) {P} (h : P ∈ E.level J.d) :
    (fun σ : J.Gal => J.bow x (J.drift σ⁻¹ P)) ∈ S := by
  obtain ⟨y,rfl⟩ := pr_surjective P
  obtain ⟨c,expansion⟩ := (W_sec J x).expansion
  let t := (detect J x y)⁻¹
  let m (i : Weight (deg J)) := E.T.mon (deg J) i y / E.T.X (J.d • y)
  have full : pr y ∈ J.full := E.level_mono (J.d_dvd.trans J.main_dvd) h
  have cm (i) : c i ∈ J.S := coeff_mem J
    (fun z hz => by rw [←expansion]; exact W_mem J x hz) i
  have mm (i) : m i ∈ J.S := J.S.div_mem (mon_mem J full _ _)
    (X_mem J (by rw [map_nsmul]; exact J.full.nsmul_mem full _))
  have tm : t ∈ J.S := J.S.inv_mem (detect_mem J x full)
  have nz : detect J x y ≠ 0 := by
    obtain ⟨e⟩ := (inferInstance : Nonempty (ℂ ≃+* Cp E.ell))
    intro z
    simpa [z] using detect_unit J x e h
  have target : (fun σ : J.Gal => J.bow x (J.drift σ⁻¹ (pr y))) =
      (fun _ => J.read t) * ∑ i, (fun _ => J.read (c i)) *
        (fun σ : J.Gal => σ.symm (J.read (m i))) := by
    funext σ
    let r := J.drift σ⁻¹ (pr y)
    have eq : E.auto (J.act σ⁻¹) (pr y) = pr (r.up+y) := by simp [r,J.drift_val _ h]

    apply J.incl.injective
    rw [incl_bow,Pi.mul_apply,Finset.sum_apply,map_mul,map_sum,J.incl_read tm]
    change Grid.chi J.d x r = (detect J x y)⁻¹ * _
    rw [eq_inv_mul_iff_mul_eq₀ nz,mul_comm,←shift,detect,expansion,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have exactm : J.act σ⁻¹ (m i) =
        E.T.mon (deg J) i (r.up+y) / E.T.X (J.d • (r.up+y)) :=
      mon_exact J i _ ⟨(y,r.up+y),eq⟩
    rw [Pi.mul_apply,map_mul,J.incl_read (cm i),mul_div_assoc,←exactm,
      ←J.act_read _ (mm i)]
    rfl
  rw [target]
  refine S.mul_mem (k _ fun v => ?_).1 (S.sum_mem fun i _ =>
    S.mul_mem (k _ fun v => ?_).1 (k _ fun v => ?_).2)
  · rw [J.fin_read v tm,←World.v_fin]
    unfold t
    rw [map_inv₀,detect_unit J x _ h, inv_one]
  · rw [J.fin_read v (cm i),←World.v_fin]
    apply (E.coeff_bound _ c (A := 1) ?_ i).trans
    · rw [E.slack_good _ E.ell_good,one_pow,one_mul]
    · intro z; rw [←expansion]; exact W_bound J x _ z
  · rw [J.fin_read v (mm i)]
    exact mon_bound J (J.fin v) i h

lemma lift_strain (x y : Grid J.d) :
    (fun σ : J.Gal => J.bow x (J.strain σ⁻¹ y)) ∈ S := by
  have h := E.grid_level _ y.property
  have eq : (fun σ : J.Gal => J.bow x (J.strain σ⁻¹ y)) =
      (fun σ => J.bow x (J.drift σ⁻¹ y.val)) * (fun _ => J.bow x y) := by
    funext σ
    have z : J.strain σ⁻¹ y = J.drift σ⁻¹ y.val + y :=
      Subtype.ext (by rw [J.coe_strain, AddSubgroup.coe_add,J.drift_val _ h,sub_add_cancel])
    rw [z,Pi.mul_apply,Bichar.add_right]
  rw [eq]
  refine S.mul_mem (lift_drift J S k x h) (k _ fun v => ?_).1
  rw [←J.fin_incl,←World.v_fin,incl_bow,Grid.chi_def,map_pow,World.v_phase,one_pow]

end EC.Job.Detector

namespace Igneous.Freeze.Keys
open EC.Job.Detector

/-- `Square.TensorLift`, stated unfolded. -/
theorem tensorLift_chip_gauge {E : Env} (J : Job E) (y : Fin E.r → Z)
    (h : ∀ i, pr (y i) ∈ E.level J.d) (p : Board J)
    (S : Subring (J.Gal → J.K))
    (k : ∀ a : J.K, (∀ v : FinEmb J.K E.ell, ‖v a‖ ≤ 1) →
      (fun _ => a) ∈ S ∧ (fun σ => σ.symm a) ∈ S) :
    (fun σ => chip J (gauge J y σ) p) ∈ S := by

  have eq : (fun σ => chip J (gauge J y σ) p) =
      (∏ i, fun σ => J.bow (pad J p i) (J.drift σ⁻¹ (pr (y i)))) *
      (∏ i, fun σ => J.bow (p (.inr i)) (J.strain σ⁻¹ (J.strut i))) := by
    funext σ
    rw [chip,gauge,tone_join,Pi.mul_apply,Finset.prod_apply,Finset.prod_apply]
    rfl
  rw [eq]
  exact S.mul_mem
    (S.prod_mem fun i _ => lift_drift J S k _ (h i))
    (S.prod_mem fun _ _ => lift_strain J S k _ _)

end Igneous.Freeze.Keys
end OAI.NumberTheory.RankCircuits
