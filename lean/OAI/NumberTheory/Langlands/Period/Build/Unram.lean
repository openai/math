module

public import OAI.ArithmeticGeometry.Langlands.CompleteUnramMap
public import OAI.NumberTheory.Langlands.Period.Build.Constants
import OAI.ArithmeticGeometry.Langlands.UnramLift
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Unramified constants in the period ring

There are enough Teichmüller roots to apply the root criterion.
The Gauss argument gives continuity and thus extends to the completed
unramified field.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Build

open ArithmeticGeometry.Langlands

open FF B Filter Topology

variable [Theory] [Theta] {p : ℕ} [Fact p.Prime]

local notation "k" => ℚ_[p]
local notation "R" => Tilt p (Cp p)
local notation "I" => Region.allPlus
local notation "A" => B p R I
local notation "φ" => frob p R

omit [Theory] [Theta] in
private theorem torsion {y : R} {n : ℕ} (hn : p.Coprime n)
    (hy : y ^ n = 1) (hs : y.sharp = 1) : y = 1 := by
  ext i
  rw [Tilt.val_one]
  induction i with
  | zero => exact hs
  | succ i ih =>
    have : y.val (i+1) ^ p.gcd n = 1 :=
      pow_gcd_eq_one.mpr ⟨(y.val_pow_p _).trans ih,
        by rw [← Tilt.val_pow, hy, Tilt.val_one]⟩
    rwa [hn.gcd_eq_one, pow_one] at this

private theorem supports : periodUnram.SupportsRoots (φ).toAlgHom := by
  intro n hn
  obtain ⟨y, hy⟩ := periodUnram.exists_primitive R hn
  have hu : (I).plus → ‖y‖ ≤ 1 := fun _ =>
    ((pow_left_inj₀ (norm_nonneg y) zero_le_one (periodUnram.pos hn).ne').mp
      (by rw [← norm_pow, hy.pow_eq_one, norm_one, one_pow])).le
  refine ⟨teich p I y, ⟨?_, ?_⟩, ?_⟩
  · rw [← teich_pow _ hu, hy.pow_eq_one, teich_one]
  · intro m hm
    have hs := congrArg (res p R Region.unit.le_allPlus) hm
    rw [map_one, map_pow, res_teich _ hu] at hs
    have hs' := congrArg (theta p (Cp p)) hs
    rw [map_one, map_pow, theta_teich, ← map_pow] at hs'
    exact hy.dvd_of_pow_eq_one m
      (torsion hn (by rw [pow_right_comm, hy.pow_eq_one, one_pow]) hs')
  · change φ _ = _
    rw [frob_apply, phi_teich _ hu, zpow_one, frobeniusEquiv_def, teich_pow _ hu]

variable [TLaws] [PeriodRings] [PeriodRingModel] [PeriodRealization]

private def lift : periodUnram p →ₐ[k] A :=
  periodUnram.lift supports (germ p all_one) (germ_injective all_one)

private theorem map_lift (x : periodUnram p) :
    germ p all_one (lift x) = algebraMap (QpBar p) _ x :=
  periodUnram.map_lift _ _ _ x

variable (p) in
public def unram : periodUnram p →ₐ[k] BCris p :=
  (BCris.ofPlus p).comp lift

public theorem map_unram (x : periodUnram p) :
    algebraMap _ (BdR p) (unram p x) = algebraMap (QpBar p) _ x :=
  (germ_allPlus _).symm.trans (map_lift x)

public theorem phi_root (x : periodUnram p) {n : ℕ} (hn : p.Coprime n) (hx : x ^ n = 1) :
    BCris.phi p (unram p x) = unram p (x ^ p) := by
  have : φ (lift x) = lift x ^ p := periodUnram.lift_root _ _ _ _ hn hx
  rw [map_pow]
  change BCris.phi p (BCris.ofPlus p (lift x)) = _
  rw [BCris.phi_ofPlus, this, map_pow]
  rfl

private theorem lift_continuous : UniformContinuous (lift (p := p)) := by
  apply uniformContinuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, tendsto_zero_iff]
  intro s hs
  have he (x : periodUnram p) : gauss s (lift x) = ‖x‖ := by
    have := gauss_ratio x.val (lift x) 1 all_one (by rw [map_lift, map_one, mul_one]) hs
    rw [gauss_one, mul_one] at this
    exact this.symm
  simp only [he]
  simpa only [norm_zero] using continuous_norm.tendsto (0 : periodUnram p)

open completeUnram

private theorem extend :
    ∃ f : completeUnram p →ₐ[k] A, Continuous f ∧ ∀ x, f (ofUnram p x) = lift x := by
  have hi : Isometry (ofUnram p) :=
    AddMonoidHomClass.isometry_of_norm _ norm_ofUnram
  have ui : IsUniformInducing (ofUnram p).toRingHom := hi.isUniformInducing
  have h : UniformContinuous (lift (p := p)).toRingHom := lift_continuous
  let f := IsDenseInducing.extendRingHom ui (denseRange p) h
  have he (x) : f (ofUnram p x) = lift x :=
    (ui.isDenseInducing (denseRange p)).extend_eq h.continuous x
  refine ⟨⟨f, ?_⟩, (uniformContinuous_uniformly_extend ui (denseRange p) h).continuous, he⟩
  intro x
  change f _ = _
  rw [← (ofUnram p).commutes x, he, AlgHom.commutes]

public theorem completeUnramMap : CompleteUnramMap where
  exists_hom p _ := by
    obtain ⟨f, hc, hf⟩ := extend (p := p)
    refine ⟨(BCris.ofPlus p).comp f, ?_, ?_, ?_⟩
    · intro g x
      suffices f (g • x) = g • f x by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, BCris.smul_ofPlus, this]
      refine (denseRange p).induction_on x (isClosed_eq
        (hc.comp (continuous_const_smul _)) ((continuous_const_smul g).comp hc)) ?_
      intro y
      apply (germ_injective all_one)
      rw [smul_ofUnram, hf, hf, ← smul_germ, map_lift, map_lift,
        periodUnram.coe_restrict, BdR.smul_bar]
      rfl
    · intro g hg x
      rw [AlgHom.comp_apply, AlgHom.comp_apply, BCris.phi_ofPlus]
      apply congrArg
      refine (denseRange p).induction_on x (isClosed_eq
        (continuous_frob.comp hc) (hc.comp (continuous_const_smul _))) ?_
      intro y
      rw [smul_ofUnram, hf, hf]
      exact periodUnram.phi_lift _ _ _ hg y
    · intro x
      rw [AlgHom.comp_apply, BCris.map_ofPlus]
      exact Set.mem_range_self _

end OAI.NumberTheory.Langlands.Period.Build
