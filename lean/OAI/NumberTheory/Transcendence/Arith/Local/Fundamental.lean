module

public import OAI.NumberTheory.Transcendence.Arith.Local.Action
import OAI.NumberTheory.Transcendence.Arith.Local.Unramified

/-!
# Fundamental characters of inertia

The character in the residue field given by the inertia action on
an element to leading order depends only on the norm of that element.
For `¬ p ∣ m`, that given by an `m`-th root of `p` surjects onto
the group of `m`-th roots of unity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IsLocalRing

variable (p : ℕ) [hp : Fact p.Prime]
variable {p} in
def tameRatio (x : (Qpbar p)ˣ) (g : GQp p) : integers (Qpbar p) :=
  ⟨g x / x.val, show ‖_‖ ≤ 1 from le_of_eq (by rw [norm_div, norm_gqp_apply, div_self
    (norm_ne_zero_iff.mpr x.ne_zero)])⟩

section
variable {p}

theorem tameRatio_coe (x : (Qpbar p)ˣ) (g : GQp p) :
    (tameRatio x g : Qpbar p) = g x / x.val := rfl

theorem tameRatio_mul (x : (Qpbar p)ˣ) (g h : GQp p) :
    tameRatio x (g * h) = tameRatio x g * (g • tameRatio x h) := by
  apply Subtype.ext
  change g (h x) / x.val = (g x / x.val) * g (h x / x.val)
  rw [map_div₀]
  field_simp

end

/-- Action on leading terms. -/
def tameCharacter : (Qpbar p)ˣ →* (inertia p →* (res (Qpbar p))ˣ) where
  toFun x := MonoidHom.toHomUnits
    { toFun := fun g => residue _ (tameRatio x g)
      map_one' := by
        rw [show tameRatio x (1 : inertia p) = 1 from Subtype.ext (div_self x.ne_zero), map_one]
      map_mul' := fun g h => by
        rw [Subgroup.coe_mul, tameRatio_mul, map_mul, ResidueField.residue_smul,
          mem_inertia.mp g.prop] }
  map_one' := MonoidHom.ext fun g => Units.ext (by
    change residue _ (tameRatio 1 g.val) = 1
    rw [show tameRatio 1 g.val = 1 from Subtype.ext (by
      simp [tameRatio_coe]), map_one])
  map_mul' x y := MonoidHom.ext fun g => Units.ext (by
    change residue _ (tameRatio (x * y) g.val) =
      residue _ (tameRatio x g.val) * residue _ (tameRatio y g.val)
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    simp [tameRatio_coe, mul_div_mul_comm])

variable {p}

theorem tameCharacter_coe (x : (Qpbar p)ˣ) (g : inertia p) :
    (tameCharacter p x g).val = residue _ (tameRatio x g) := rfl

theorem locallyConstant_tameCharacter (x : (Qpbar p)ˣ) :
    IsLocallyConstant (tameCharacter p x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun g => ?_)
  filter_upwards [(continuous_subtype_val.tendsto g).eventually
    (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x.val) g.val)] with h hh
  apply Units.ext
  rw [tameCharacter_coe, tameCharacter_coe]
  exact congrArg _ (Subtype.ext (by rw [tameRatio_coe, tameRatio_coe, hh]))

theorem finite_range_tameCharacter (x : (Qpbar p)ˣ) :
    Finite (tameCharacter p x).range := by
  have : CompactSpace (inertia p) := isCompact_iff_compactSpace.mp (isClosed_inertia p).isCompact
  exact (locallyConstant_tameCharacter x).range_finite

variable {x y : (Qpbar p)ˣ}

theorem tameCharacter_eq_one (hx : ‖x.val‖ = 1) :
    tameCharacter p x = 1 := by
  refine MonoidHom.ext (fun g => Units.ext ?_)
  let z : integers (Qpbar p) := ⟨_, hx.le⟩
  have hz : residue _ z ≠ 0 := residue_eq_zero_iff_norm.not.mpr (not_lt.mpr hx.ge)
  rw [tameCharacter_coe]
  apply mul_right_cancel₀ hz
  have e : tameRatio x g * z = g.val • z := Subtype.ext (div_mul_cancel₀ _ x.ne_zero)
  change _ = 1 * _
  rw [← map_mul, e, ResidueField.residue_smul, mem_inertia.mp g.prop, one_mul]

theorem tameCharacter_eq (h : ‖x.val‖ = ‖y.val‖) : tameCharacter p x = tameCharacter p y := by
  rw [← div_eq_one, ← map_div (tameCharacter p)]
  refine tameCharacter_eq_one ?_
  rw [Units.val_div_eq_div_val, norm_div, h, div_self (norm_ne_zero_iff.mpr y.ne_zero)]

theorem tameCharacter_unram (hx : x.val ∈ unram p) : tameCharacter p x = 1 :=
  MonoidHom.ext fun g => Units.ext (by
    rw [tameCharacter_coe, show tameRatio x g = 1 from Subtype.ext (by
      rw [tameRatio_coe, (mem_unram p).mp hx g g.prop, div_self x.ne_zero]; rfl), map_one]
    rfl)

variable (x)

theorem tameCharacter_conj (f : GQp p) (g : inertia p) :
    (tameCharacter p x (MulAut.conjNormal f g)).val = f • (tameCharacter p x g).val := by
  let h := MulAut.conjNormal f g
  have eq : h.val * f = f * g.val := inv_mul_cancel_right ..
  have nz : residue _ (tameRatio x f) ≠ 0 := residue_eq_zero_iff_norm.not.mpr (by
    change ¬ ‖f x / x.val‖ < 1
    simp [norm_div, x.ne_zero])
  change (tameCharacter p x h).val = f • (tameCharacter p x g).val
  rw [tameCharacter_coe, tameCharacter_coe]
  apply mul_right_cancel₀ nz
  rw [← mem_inertia.mp h.prop (residue _ (tameRatio x f)),
      ← ResidueField.residue_smul, ← map_mul, ← tameRatio_mul, eq, tameRatio_mul]
  rw [map_mul, ResidueField.residue_smul, ResidueField.residue_smul, mem_inertia.mp h.prop,
    mul_comm]

section
variable (p)

theorem exists_tame_radical {m : ℕ} (hm : m ≠ 0) : ∃ w : (Qpbar p)ˣ, w.val ^ m = p := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qpbar p) (Nat.pos_of_ne_zero hm)
  have : w ≠ 0 := by
    rintro rfl
    exact (Nat.cast_ne_zero.mpr hp.out.pos.ne') (hw.symm.trans (zero_pow hm))
  exact ⟨Units.mk0 w this, hw⟩

/-- Fundamental character with denominator `m`, trivial by convention when `m=0`. -/
def fundamental (m : ℕ) : inertia p →* (res (Qpbar p))ˣ :=
  if hm : m ≠ 0 then tameCharacter p (exists_tame_radical p hm).choose else 1

end
variable {m : ℕ} {x}

theorem fundamental_eq (hm : m ≠ 0) (hx : x.val ^ m = p) :
    fundamental p m = tameCharacter p x := by
  rw [fundamental, dite_eq_left hm]
  refine tameCharacter_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hm).mp ?_)
  rw [← norm_pow, ← norm_pow, (exists_tame_radical p hm).choose_spec, hx]

theorem fundamental_pow (g : inertia p) : fundamental p m g ^ m = 1 := by
  obtain rfl | hm := eq_or_ne m 0
  · rw [pow_zero]
  obtain ⟨w, hw⟩ := exists_tame_radical p hm
  rw [fundamental_eq hm hw, ← MonoidHom.pow_apply, ← map_pow (tameCharacter p), tameCharacter_unram]
  · rfl
  · rw [Units.val_pow_eq_pow_val, hw]
    exact natCast_mem _ _

theorem unram_of_tameCharacter (hm : ¬ p ∣ m) (hx : x.val ^ m ∈ unram p)
    (ht : tameCharacter p x = 1) :
    x.val ∈ unram p := by
  refine (mem_unram p).mpr (fun g hg => (div_eq_one_iff_eq x.ne_zero).mp ?_)
  let g' : inertia p := ⟨g, hg⟩
  have e : residue _ (tameRatio x g') = residue _ 1 := by
    rw [← tameCharacter_coe, ht, map_one]
    rfl
  refine eq_of_pow_eq_one hm ?_ (one_pow _) (residue_eq_iff_norm.mp e)
  rw [div_pow, ← map_pow, (mem_unram p).mp hx g hg, div_self (pow_ne_zero _ x.ne_zero)]

theorem dvd_of_fundamental_pow (hm : ¬ p ∣ m) {a : ℕ}
    (h : ∀ g, fundamental p m g ^ a = 1) :
    m ∣ a := by
  have hm0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero _)
  obtain ⟨w, hw⟩ := exists_tame_radical p hm0
  have hu : (w ^ a).val ∈ unram p := unram_of_tameCharacter hm (by
    rw [Units.val_pow_eq_pow_val, pow_right_comm, hw]
    exact pow_mem (natCast_mem _ _) _) (by
    rw [map_pow, ← fundamental_eq hm0 hw]
    exact MonoidHom.ext fun g => (MonoidHom.pow_apply ..).trans (h g))
  obtain ⟨n, hn⟩ := unramNorm_unram p ⟨_, hu⟩ (fun e => (w ^ a).ne_zero (congrArg Subtype.val e))
  change ‖(w ^ a).val‖ = _ at hn

  have e : -(a : ℤ) = n * m := by
    refine (zpow_right_strictMono₀ (by exact_mod_cast hp.out.one_lt : 1 < (p : ℝ))).injective ?_
    rw [zpow_neg, zpow_mul, zpow_natCast, zpow_natCast, ← hn,
      ← norm_pow, Units.val_pow_eq_pow_val, pow_right_comm, hw, norm_pow, norm_p, inv_pow]
  exact_mod_cast (show (m : ℤ) ∣ (a : ℤ) by rw [← dvd_neg, e]; exact dvd_mul_left ..)

theorem fundamental_primitive (hm : ¬ p ∣ m) :
    ∃ g, IsPrimitiveRoot (fundamental p m g) m := by
  let H := (fundamental p m).range
  have hm0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero _)
  have : Finite H := by
    obtain ⟨w, hw⟩ := exists_tame_radical p hm0
    unfold H
    rw [fundamental_eq hm0 hw]
    exact finite_range_tameCharacter w
  obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  obtain ⟨g, hg⟩ := x.prop
  have e : orderOf (fundamental p m g) = m := by
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (fundamental_pow _))
    rw [hg, Subgroup.orderOf_coe, hx]
    exact dvd_of_fundamental_pow hm (fun g => by
      simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg Subtype.val
        (pow_card_eq_one' (x := (⟨_, g, rfl⟩ : H))))
  exact ⟨g, by simpa only [e] using IsPrimitiveRoot.orderOf (fundamental p m g)⟩

theorem fundamental_surj (hm : ¬ p ∣ m) {z : (res (Qpbar p))ˣ} (hz : z ^ m = 1) :
    ∃ g, fundamental p m g = z := by
  have : NeZero m := ⟨fun e => hm (e ▸ dvd_zero _)⟩
  obtain ⟨g, hg⟩ := fundamental_primitive hm
  obtain ⟨a, _, ha⟩ := hg.eq_pow_of_mem_rootsOfUnity hz
  exact ⟨g ^ a, (map_pow ..).trans ha⟩

end OAI.NumberTheory.Transcendence.Arith.Local
