module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Model
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob
public import OAI.NumberTheory.Transcendence.Arith.Local.Unramified

/-!
# Economy under unramified extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open Arith Arith.Local WeierstrassCurve
open IsLocalRing

variable {q : Nat.Primes}

namespace Unram

lemma scale (x : unram q) (hx : x ≠ 0) :
    ∃ c : ℚ_[q]ˣ, ‖(c : ℚ_[q])‖ = ‖x‖ := by
  obtain ⟨n,h⟩ := unramNorm_unram q x hx
  exact ⟨Units.mk0 ((q.val : ℚ_[q]) ^ (-n))
    (zpow_ne_zero _ (Nat.cast_ne_zero.mpr q.2.ne_zero)), by simp [h]⟩

def incl (q : Nat.Primes) : ℚ_[q] →+* unram q :=
  algebraMap _ _

lemma norm_incl (y : ℚ_[q]) : ‖incl q y‖ = ‖y‖ := norm_algebraMap' _ y

def phi (q : Nat.Primes) : unram q →+* unram q :=
  MulSemiringAction.toRingHom _ _ (Frob q)

lemma phi_incl (y : ℚ_[q]) : phi q (incl q y) = incl q y :=
  smul_algebraMap ..

lemma norm_phi (x : unram q) : ‖phi q x‖ = ‖x‖ :=
  (isometry_smul (unram q) (Frob q)).norm_map_of_map_zero (smul_zero _) x

lemma small (x : unram q) (hx : ‖x‖ ≤ 1) (h : ‖phi q x - x‖ < 1) :
    ∃ y, ‖x - incl q y‖ < 1 := by
  let a : OBar q := ⟨x, hx⟩
  have ha : residue (OBar q) a ∈ (⊥ : Subfield (kBar q)) := by
    rw [Subfield.mem_bot_iff_pow_eq_self _ q.val, ← (isGeoFrob_Frob q).inv_res, inv_inv,
      ← ResidueField.residue_smul, residue_eq_iff_norm]
    exact h
  obtain ⟨b,hb⟩ : residue (OBar q) a ∈
      (algebraMap (res ℚ_[q]) (kBar q)).fieldRange := (show (⊥ : Subfield (kBar q)) ≤ _ from bot_le) ha
  obtain ⟨b,rfl⟩ := residue_surjective b
  rw [ResidueField.algebraMap_residue, eq_comm, residue_eq_iff_norm] at hb
  exact ⟨b, hb⟩

lemma approx (x : unram q) {d : ℝ} (h : ‖phi q x - x‖ ≤ d) :
    ∃ y, ‖incl q y - x‖ ≤ d := by
  have : Continuous (fun y => ‖incl q y - x‖) :=
    ((continuous_algebraMap ..).sub continuous_const).norm
  obtain ⟨y,hy⟩ := this.exists_forall_le' 0 (by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually
      (Filter.eventually_ge_atTop (‖x‖ + ‖x‖))] with z hz
    rw [map_zero, zero_sub, norm_neg]
    have hr := norm_add_le (incl q z - x) x
    rw [sub_add_cancel, norm_incl] at hr
    exact le_of_add_le_add_right (hz.trans hr))
  use y
  by_contra! hbad
  let a := incl q y - x
  have ha : a ≠ 0 := norm_pos_iff.mp (((norm_nonneg _).trans h).trans_lt hbad)
  obtain ⟨c,hc⟩ := scale a ha
  have hφ : ‖phi q a - a‖ < ‖a‖ := by
    rw [show phi q a - a = -(phi q x - x) by unfold a; rw [map_sub,phi_incl]; abel, norm_neg]
    exact h.trans_lt hbad
  obtain ⟨z,hz⟩ := small (a / incl q c)
    (by rw [norm_div, norm_incl, hc, div_self (norm_ne_zero_iff.mpr ha)])
    (by rw [map_div₀, phi_incl, ← sub_div, norm_div, norm_incl, hc]
        exact (div_lt_one (norm_pos_iff.mpr ha)).mpr hφ)
  rw [div_sub' ((map_ne_zero (incl q)).mpr c.ne_zero), norm_div, norm_incl, hc,
    div_lt_one (norm_pos_iff.mpr ha)] at hz
  refine (hy (y - c * z)).not_gt ?_
  rw [map_sub, map_mul, sub_right_comm]
  exact hz

abbrev O (q : Nat.Primes) := integers (unram q)
abbrev inj (q : Nat.Primes) := algebraMap (O q) (unram q)

lemma lift_unit (x : unram q) (hx : ‖x‖ = 1) :
    ∃ a : (O q)ˣ, inj q a = x :=
  let x' : O q := ⟨x,hx.le⟩
  have hu : IsUnit x' := isUnit_iff_norm.mpr hx
  ⟨hu.unit, rfl⟩

/-- Box of changes, up to integral change on the left. -/
@[mk_iff]
structure Box (v w : VariableChange (unram q)) : Prop where
  u : ‖w.u.val‖ = ‖v.u.val‖
  r : ‖w.r - v.r‖ ≤ ‖v.u.val‖ ^ 2
  s : ‖w.s - v.s‖ ≤ ‖v.u.val‖
  t : ‖w.t - v.t - (w.r - v.r) * v.s‖ ≤ ‖v.u.val‖ ^ 3

lemma box_mul (v g : VariableChange (unram q)) :
    Box v (g*v) ↔ ‖g.u.val‖ = 1 ∧ ‖g.r‖ ≤ 1 ∧ ‖g.s‖ ≤ 1 ∧ ‖g.t‖ ≤ 1 := by
  have et : (g*v).t - v.t - ((g*v).r - v.r) * v.s = g.t * v.u.val ^ 3 := by
    simp only [VariableChange.mul_def]
    ring
  rw [box_iff, et, VariableChange.mul_def]
  simp

lemma box_iff_exists (v w : VariableChange (unram q)) :
    Box v w ↔ ∃ g : VariableChange (O q), w = g.map (inj q) * v := by
  constructor
  · obtain ⟨g,rfl⟩ : ∃ g, w = g*v := ⟨w * v⁻¹, by group⟩
    rw [box_mul]
    rintro ⟨hu,hr,hs,ht⟩
    obtain ⟨u,eu⟩ := lift_unit _ hu
    let a : VariableChange (O q) := ⟨u,⟨_,hr⟩,⟨_,hs⟩,⟨_,ht⟩⟩
    have : a.map (inj q) = g := VariableChange.ext (Units.ext eu) rfl rfl rfl
    exact ⟨a,by rw [this]⟩
  · rintro ⟨g,rfl⟩
    exact (box_mul ..).mpr
      ⟨isUnit_iff_norm.mp g.u.isUnit, g.r.prop, g.s.prop, g.t.prop⟩

/-- Descent of a Frobenius-stable box. -/
lemma box_descend (v : VariableChange (unram q)) (h : Box v (v.map (phi q))) :
    ∃ w : VariableChange ℚ_[q], Box v (w.map (incl q)) := by
  let d := ‖v.u.val‖
  obtain ⟨u,hu⟩ := scale _ v.u.ne_zero
  obtain ⟨r,hr⟩ := approx v.r h.r
  obtain ⟨s,hs⟩ := approx v.s h.s
  let z := v.t + (incl q r - v.r) * v.s
  have hz : ‖phi q z - z‖ ≤ d ^ 3 := by
    rw [show phi q z - z =
      (phi q v.t - v.t - (phi q v.r - v.r) * v.s) +
        phi q (incl q r - v.r) * (phi q v.s - v.s) by
          simp only [z, map_add, map_sub, map_mul, phi_incl]
          ring]
    apply (IsUltrametricDist.norm_add_le_max ..).trans
    refine max_le h.t ?_
    rw [norm_mul, norm_phi, pow_succ]
    exact mul_le_mul hr h.s (norm_nonneg _) (sq_nonneg _)
  obtain ⟨t,ht⟩ := approx z hz
  refine ⟨⟨u,r,s,t⟩, (norm_incl _).trans hu, hr, hs, ?_⟩
  rw [sub_sub]
  exact ht

private lemma closed (R K : Type) [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] : IsIntegrallyClosedIn R K :=
  inferInstance

/-- Two equal-size changes yielding integral equations are in the same box. -/
lemma box_of_integral (E : WeierstrassCurve (unram q)) (v w : VariableChange (unram q))
    (hv : (v • E).IsIntegral (O q)) (hw : (w • E).IsIntegral (O q))
    (hu : ‖w.u.val‖ = ‖v.u.val‖) : Box v w := by
  obtain ⟨g,rfl⟩ : ∃ g, w = g*v := ⟨w * v⁻¹, by group⟩
  obtain ⟨M,hM⟩ := hv.integral
  obtain ⟨N,hN⟩ := hw.integral
  rw [mul_smul, hM] at hN
  have eq : ‖g.u.val‖ = 1 := by simpa [VariableChange.mul_def] using hu
  have := closed (O q) (unram q)
  obtain ⟨a,ha,-⟩ := exists_change_of_unit hN (lift_unit _ eq)
  exact (box_iff_exists ..).mpr ⟨a, by rw [← ha]⟩

lemma integral_descend (E : WeierstrassCurve ℚ_[q]) (M : WeierstrassCurve (O q))
    (e : E.map (incl q) = M.map (inj q)) :
    E.IsIntegral ℤ_[q] := by
  have h (x : ℚ_[q]) (y : O q) (he : incl q x = inj q y) :
      ∃ z : ℤ_[q], algebraMap ℤ_[q] ℚ_[q] z = x :=
    ⟨⟨x, by rw [← norm_incl, he]; exact y.prop⟩, rfl⟩
  exact isIntegral_of_exists_lift _
    (h _ M.a₁ (congrArg a₁ e)) (h _ M.a₂ (congrArg a₂ e)) (h _ M.a₃ (congrArg a₃ e))
    (h _ M.a₄ (congrArg a₄ e)) (h _ M.a₆ (congrArg a₆ e))

lemma integral_move_descend (E : WeierstrassCurve ℚ_[q]) (v : VariableChange (unram q))
    (M : WeierstrassCurve (O q)) (hv : v • E.map (incl q) = M.map (inj q)) :
    ∃ w : VariableChange ℚ_[q], (w • E).IsIntegral ℤ_[q] ∧ ‖w.u.val‖ = ‖v.u.val‖ := by
  have b : Box v (v.map (phi q)) := by
    refine box_of_integral (E.map (incl q)) _ _ ⟨⟨M,hv⟩⟩ ?_ (norm_phi _)
    let ψ := MulSemiringAction.toRingHom _ (O q) (Frob q)
    refine ⟨⟨M.map ψ, ?_⟩⟩
    have e : (E.map (incl q)).map (phi q) = E.map (incl q) :=
      congrArg E.map (show (phi q).comp (incl q) = incl q from RingHom.ext phi_incl)
    rw [← e, map_variableChange, hv]
    rfl
  obtain ⟨w,b⟩ := box_descend v b
  obtain ⟨g,hg⟩ := (box_iff_exists ..).mp b
  refine ⟨w, integral_descend _ (g • M) ?_, (norm_incl _).symm.trans b.u⟩
  rw [← map_variableChange, hg, mul_smul, hv, map_variableChange]

end Unram

open Unram

variable {M : WeierstrassCurve ℤ_[q]}

lemma Economical.unramified (h : Economical ℚ_[q] M) :
    Economical (unram q) (M.map (algebraMap ℤ_[q] (O q))) := by
  intro v N hv
  obtain ⟨w,⟨⟨N₀,hw⟩⟩,he⟩ :=
    integral_move_descend (M.map (algebraMap ℤ_[q] ℚ_[q])) v N hv
  obtain ⟨z,hz⟩ := h w N₀ hw
  refine ⟨⟨(v.u⁻¹).val, ?_⟩,rfl⟩
  rw [mem_integers, Units.val_inv_eq_inv_val, norm_inv, ← he, ← norm_inv,
    ← Units.val_inv_eq_inv_val, ← hz]
  exact z.prop

lemma IsModel.unramified {E : WeierstrassCurve ℚ_[q]} (h : IsModel E M) :
    IsModel (E.map (algebraMap ℚ_[q] (unram q))) (M.map (algebraMap ℤ_[q] (O q))) where
  eco := h.eco.unramified
  iso := by
    obtain ⟨v,hv⟩ := h.iso
    exact ⟨v.map _, by rw [map_variableChange, hv]; rfl⟩

end OAI.NumberTheory.Transcendence.Modularity.EC
