module

public import OAI.NumberTheory.Transcendence.Arith.Local.Cut
public import OAI.NumberTheory.Transcendence.Arith.Local.Fundamental
import OAI.NumberTheory.Transcendence.Arith.Local.Unramified
import OAI.NumberTheory.Transcendence.Arith.Local.Ax

/-!
# Inertia eigenvectors in a truncated valuation ring

A sufficiently accurate inertia eigenvector for a character into
the `m`-th roots of unity has valuation `b/m` for an integer `b`,
and thus has character the `b`-th power of the fundamental character.
The key step is the Ax estimate applied to the `m`-th power
of a lift.

Here the residue field is identified with that of `Qpbar`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local.Cut

open IsLocalRing

variable {p L : ℕ} [hp : Fact p.Prime]

def ofAlg (L : ℕ) : integers (Qpbar p) →+* Cut p L :=
  (mk L).comp (algebraMap _ _)

theorem ofAlg_surjective : Function.Surjective (ofAlg (p := p) L) := by
  have hd : DenseRange (algebraMap (integers (Qpbar p)) (integers ℂ_[p])) :=
    denseRange_algebraMap_int UniformSpace.Completion.denseRange_coe
  intro x
  obtain ⟨x, rfl⟩ := mk_surjective x
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (r_pos p (L / (p : ℝ)))
  exact ⟨y, (mk_eq.mpr (by rw [← dist_eq_norm]; exact hy.le)).symm⟩

theorem act_ofAlg (g : GQp p) (x : integers (Qpbar p)) :
    act g (ofAlg L x) = ofAlg L (g • x) := by
  unfold ofAlg
  rw [RingHom.comp_apply, RingHom.comp_apply, act_mk]
  exact congrArg _ (Subtype.ext (algebraMap_gqp_apply g x).symm)

theorem val_ofAlg_ge {x : integers (Qpbar p)} {v : ℝ} :
    v ≤ (ofAlg L x).val ↔ v ≤ L / (p : ℝ) ∧ ‖x‖ ≤ r p v := by
  rw [ofAlg, RingHom.comp_apply, val_mk_ge, norm_algebraMap_integers]

theorem norm_of_val_ofAlg_lt {x : integers (Qpbar p)}
    (hx : (ofAlg L x).val < L / (p : ℝ)) : ‖x‖ = r p (ofAlg L x).val := by
  unfold ofAlg at *
  rw [RingHom.comp_apply] at *
  exact (norm_algebraMap_integers x).symm.trans (norm_of_val_mk_lt hx)

theorem val_lt_top {x : Cut p L} : x.val < L / (p : ℝ) ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (val_le _)]
  exact (val_eq_top x).not

theorem dvd_of_val_le {x y : Cut p L} (h : x.val ≤ y.val) : x ∣ y := by
  obtain rfl | hy := eq_or_ne y 0
  · exact dvd_zero _
  have hx := val_lt_top.mp (h.trans_lt (val_lt_top.mpr hy))
  rw [← mk_lift x, ← mk_lift y]
  exact map_dvd _ (dvd_iff_norm_le.mpr (by rw [norm_lift hx, norm_lift hy]; exact (r_le p).mpr h))

theorem val_cancel {x y z : Cut p L} (e : x * y = x * z) :
    L / (p : ℝ) - x.val ≤ val (y - z) := by
  rw [← sub_eq_zero, ← mul_sub, ← val_eq_top, val_mul] at e
  exact sub_le_iff_le_add'.mpr (e.ge.trans (min_le_left ..))

structure Good (p L : ℕ) : Prop where
  pos : 0 < L
  le : L ≤ p

namespace Good

variable (s : Good p L)
include s

theorem r_val_lt {x : integers (Qpbar p)} :
    0 < (ofAlg L x).val ↔ ‖x‖ < 1 := by
  rw [← r_lt p, r_zero, ofAlg, RingHom.comp_apply, r_val_mk, norm_algebraMap_integers,
      max_lt_iff, and_iff_right (by
        rw [← r_zero p, r_lt]
        exact div_pos (Nat.cast_pos.mpr s.pos) (p_pos p))]

def red : Cut p L →+* res (Qpbar p) :=
  (ofAlg L).liftOfSurjective ofAlg_surjective ⟨residue _, fun x hx =>
    residue_eq_zero_iff_norm.mpr (s.r_val_lt.mp (by
      rw [RingHom.mem_ker.mp hx, val_zero]
      exact div_pos (Nat.cast_pos.mpr s.pos) (p_pos p)))⟩

theorem red_ofAlg (x : integers (Qpbar p)) : s.red (ofAlg L x) = residue _ x := by
  change (s.red.comp _) x = _
  rw [red, RingHom.liftOfSurjective_comp]

theorem red_eq_zero {x : Cut p L} : s.red x = 0 ↔ 0 < x.val := by
  obtain ⟨x, rfl⟩ := ofAlg_surjective x
  rw [red_ofAlg, residue_eq_zero_iff_norm, s.r_val_lt]

theorem red_act (g : inertia p) (x : Cut p L) : s.red (act g x) = s.red x := by
  obtain ⟨x, rfl⟩ := ofAlg_surjective x
  rw [act_ofAlg, red_ofAlg, red_ofAlg, ResidueField.residue_smul, mem_inertia.mp g.prop]

theorem red_cancel {x y z : Cut p L} (hx : x ≠ 0) (e : x * y = x * z) :
    s.red y = s.red z := by
  rw [← sub_eq_zero, ← map_sub, red_eq_zero]
  exact (sub_pos.mpr (val_lt_top.mpr hx)).trans_le (val_cancel e)

theorem p_zero : (p : Cut p L) = 0 := by
  rw [← map_natCast (Cut.mk (p := p) L), mk_eq_zero, norm_p_integers, ← r_one, r_le]
  exact (div_le_one (p_pos p)).mpr (Nat.cast_le.mpr s.le)

omit s in
private theorem unramSurj : ∀ z : res (Qpbar p), ∃ x : integers (Qpbar p),
    (x : Qpbar p) ∈ unram p ∧ residue _ x = z := by
  intro z
  obtain ⟨z, rfl⟩ := surjective_res_unram p z
  obtain ⟨x, rfl⟩ := residue_surjective z
  rw [ResidueField.algebraMap_residue]
  exact ⟨_, x.val.prop, rfl⟩

theorem exists_coeff : ∃ f : res (Qpbar p) →+* Cut p L,
    ∀ x : integers (Qpbar p), (x : Qpbar p) ∈ unram p → f (residue _ x) = ofAlg L x := by
  let a := algebraMap (integers (unram p)) (integers (Qpbar p))
  let b := (residue _).comp a
  have surj : Function.Surjective b := by
    intro z
    obtain ⟨x, hx, he⟩ := unramSurj z
    exact ⟨⟨⟨_, hx⟩, x.prop⟩, he⟩
  have ker : RingHom.ker b ≤ RingHom.ker ((ofAlg L).comp a) := by
    intro x hx
    have nx : ‖a x‖ < 1 := residue_eq_zero_iff_norm.mp hx
    obtain ⟨y, rfl⟩ := (unramNorm_unram p).dvd_of_lt_one (show ‖x‖ < 1 from nx)
    rw [RingHom.mem_ker, map_mul, map_natCast, s.p_zero, zero_mul]
  refine ⟨b.liftOfSurjective surj ⟨_, ker⟩, fun x hx => ?_⟩
  exact RingHom.congr_fun (b.liftOfSurjective_comp surj ⟨_, ker⟩) ⟨⟨_, hx⟩, x.prop⟩

def coeff : res (Qpbar p) →+* Cut p L := s.exists_coeff.choose

theorem coeff_residue (x : integers (Qpbar p)) (hx : (x : Qpbar p) ∈ unram p) :
    s.coeff (residue _ x) = ofAlg L x :=
  s.exists_coeff.choose_spec x hx

theorem red_coeff (z) : s.red (s.coeff z) = z := by
  obtain ⟨x, hx, rfl⟩ := unramSurj z
  rw [coeff_residue _ _ hx, red_ofAlg]

theorem act_coeff (g : inertia p) (z) : act g (s.coeff z) = s.coeff z := by
  obtain ⟨x, hx, rfl⟩ := unramSurj z
  rw [coeff_residue _ _ hx, act_ofAlg]
  exact congrArg _ (Subtype.ext ((mem_unram p).mp hx g g.prop))

end Good

private theorem ax_norm {y : Qpbar p} (hy : y ≠ 0) {v : ℝ} (hv : 4 / (p : ℝ) < v)
    (h : ∀ g : inertia p, ‖g • y - y‖ ≤ ‖y‖ * r p v) :
    ∃ b : ℤ, ‖y‖ = r p b := by
  have fin := finite_orbit_gal (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) y)
  have pos := norm_pos_iff.mpr hy
  obtain ⟨z, hz, herr⟩ := ax p y (fin.subset (MulAction.orbit_subgroup_subset ..))
    (mul_pos pos (r_pos p _)) h
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  have loss : (p : ℝ) / (p - 1 : ℝ) ^ 2 ≤ 4 / (p : ℝ) := by
    have : 0 < (p : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ (by positivity) (p_pos p)]
    nlinarith only [hp2]
  have close : ‖z - y‖ < ‖y‖ := by
    rw [norm_sub_rev]
    refine herr.trans_lt ?_
    rw [mul_assoc, r, ← Real.rpow_add (p_pos p)]
    exact mul_lt_of_lt_one_right pos
      (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_p p)
        (by rw [add_comm]; exact neg_add_neg_iff_lt.mpr (loss.trans_lt hv)))
  have e : ‖z‖ = ‖y‖ := by
    rw [← sub_add_cancel z y, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm close.ne,
      max_eq_right close.le]

  have mem := (mem_unram p).mpr (fun g hg => hz ⟨g, hg⟩)
  obtain ⟨b, hb⟩ := unramNorm_unram p ⟨z, mem⟩ (norm_pos_iff.mp (pos.trans_eq e.symm))
  exact ⟨-b, by rw [← e, r, Int.cast_neg, neg_neg, Real.rpow_intCast]; exact hb⟩

private theorem char_of_norm {m : ℕ} (hm : m ≠ 0) {x : (Qpbar p)ˣ} {b : ℤ}
    (h : ‖x.val‖ ^ m = r p b) :
    tameCharacter p x = fundamental p m ^ b := by
  obtain ⟨w, hw⟩ := exists_tame_radical p hm
  rw [fundamental_eq hm hw, ← map_zpow (tameCharacter p)]
  refine tameCharacter_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm).mp ?_)
  rw [h, ← norm_pow, ← Units.val_pow_eq_pow_val, ← zpow_natCast _ m, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast,
    Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, hw, norm_zpow, norm_p, r,
    Real.rpow_neg (p_pos p).le, Real.rpow_intCast, inv_zpow]

/-- Reading the inertia character of an eigenvector. -/
theorem Good.eigen (s : Good p L)
    {α : Cut p L} (hα : α.val < ((L : ℝ) - 4) / (p : ℝ))
    {m : ℕ} (hm : m ≠ 0)
    {χ : inertia p → res (Qpbar p)} (hmχ : ∀ g, χ g ^ m = 1)
    (eqv : ∀ g : inertia p, act g α = s.coeff (χ g) * α) :
    ∃ b : ℤ, (b : ℝ) = m * α.val ∧ ∀ g, χ g = (fundamental p m g ^ b).val := by
  have hv : 4 / (p : ℝ) < L / (p : ℝ) - α.val := by
    rw [sub_div] at hα
    linarith
  have lt : α.val < L / (p : ℝ) := sub_pos.mp (lt_of_le_of_lt (by positivity) hv)
  have ne := val_lt_top.mp lt
  obtain ⟨a, ha⟩ := ofAlg_surjective α
  have n : ‖a‖ = r p α.val := by
    rw [← ha]
    exact norm_of_val_ofAlg_lt (by rwa [ha])
  let x : (Qpbar p)ˣ := Units.mk0 a (norm_pos_iff.mp ((r_pos p _).trans_eq n.symm))
  have key (g : inertia p) : α * ofAlg L (tameRatio x g) = s.coeff (χ g) * α := by
    rw [← eqv, ← ha, act_ofAlg, ← map_mul]
    exact congrArg _ (Subtype.ext (mul_div_cancel₀ _ x.ne_zero))

  -- Raising to m, but keeping the full accuracy by working with ratios.
  obtain ⟨b, hb⟩ := ax_norm (pow_ne_zero m x.ne_zero) hv (by
    intro g
    have h : L / (p : ℝ) - α.val ≤ val (ofAlg L ((tameRatio x g ^ m) - 1)) := by
      rw [map_sub, map_pow, map_one]
      apply val_cancel
      rw [(SemiconjBy.pow_right (key g) m).eq, ← map_pow, hmχ, map_one, mul_comm]
    have ratio := (val_ofAlg_ge.mp h).2
    rw [show g • (x.val ^ m) - x.val ^ m =
          x.val ^ m * (((tameRatio x g ^ m) - 1 : integers (Qpbar p)) : Qpbar p) by
      change g.val (x.val ^ m) - _ = _ * ((g.val x / x.val) ^ m - 1)
      rw [map_pow, mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero m x.ne_zero)],
        norm_mul]
    exact mul_le_mul_of_nonneg_left ratio (norm_nonneg _))
  rw [norm_pow] at hb
  refine ⟨b, (r_strictAnti p).injective ?_, fun g => ?_⟩
  · rw [← hb, ← r_pow, ← n]; rfl
  · have e := s.red_cancel ne ((key g).trans (mul_comm ..))
    rw [s.red_coeff, s.red_ofAlg, ← tameCharacter_coe, char_of_norm hm hb,
        MonoidHom.zpow_apply] at e
    exact e.symm

end OAI.NumberTheory.Transcendence.Arith.Local.Cut
