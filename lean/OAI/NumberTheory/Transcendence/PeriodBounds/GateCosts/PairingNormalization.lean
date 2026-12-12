module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.RegisterPairing
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PointwiseDrift
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SparsePerturbation

/-!
# Whole-register pairing and normalization pins

As in particular `MetricFlow` (especially SVD, drone calculus),
MatrixAction, Mail and Marker; see also SpotPulse.

-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology
open scoped Alphabet unitInterval

open Presentation
open scoped BigOperators Matrix.Norms.L2Operator

variable {Q : Type} [Fintype Q] [Nonempty Q] [DecidableEq Q]
variable {F : ThermalInput} {n : ℕ}

private lemma chorus : JointEstimates Q where
  shear e w := drone_single (by rw [additive_val, Matrix.det_transvection_of_ne _ _ e])
  phase w h c z := by
    rw [drone_wave]
    let d q := (c * (z * w q)).re
    change 𝔼 q, d q = 0
    obtain ⟨e,h⟩ := h
    have r : -(𝔼 q, d q) = 𝔼 q, d q := by
      rw [← Finset.expect_neg_distrib]
      exact Fintype.expect_equiv e _ _ fun q => by simp only [d, h, mul_neg, Complex.neg_re]
    linarith
  blocks R _ _ _ g := by
    -- as MatrixAction.Holomorphic
    have e : (block g).val.det = ∏ q, (g q).val.det :=
      (Matrix.det_reindex_self (Equiv.prodComm ..)
        (Matrix.blockDiagonal (fun q => (g q).val))).trans (Matrix.det_blockDiagonal _)
    simp only [drone, e, norm_prod,
      Real.log_prod (fun _ _ => norm_ne_zero_iff.mpr (ComplexGL.det_ne _)),
      Fintype.card_prod, Nat.cast_mul, Finset.expect_eq_sum_div_card, Finset.card_univ,
      ← Finset.sum_div]
    rw [div_div, mul_comm]
  spreadGates _ _ _ g := drone_spread g
  full _ _ _ g x y := by
    simp only [level, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    rw [spread_entry g, drone_spread g, ← Finset.sum_neg_distrib,
      Real.exp_sum, Complex.ofReal_prod]

public lemma norm_additive {i j : Q} (e : i ≠ j) {w : ℂ} {C} (h : ‖w‖ ≤ C) :
    ‖(additive e w).val‖ ≤ Real.exp C := by
  rw [additive_val, Matrix.transvection]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,Matrix.l2_opNorm_single,add_comm]
  exact (add_le_add_left h _).trans (Real.add_one_le_exp _)

variable {X Y : Safe F.b.arch}

private lemma postlude (Z : Safe F.b.arch)
    (g : ∀ t, X t → ComplexGL (Y t)) (h : BoundedSurj (Tube.blocks g)) :
    let d := glide (Tube.blocks g) ⨷ idG (A := Z)
    let z := Tube.blocks (fun t x => (g t x).kronecker (1 : ComplexGL (Z t)))
    BoundedSurj z ∧ glide z = invG assocG ⨟ d ⨟ assocG := by
  intro d z
  have e : z = Tube.rewire (fun _ => Equiv.prodAssoc ..) ((Tube.blocks g).par 1) := by
    unfold z
    funext t
    ext x y
    rw [Tube.blocks, block_apply, kron_apply, Tube.rewire, Tube.par,
      wire_apply, kron_apply, Tube.blocks, block_apply, ite_mul, zero_mul]; rfl
  rw [e]
  convert certify_wire (Y := X ◇ Y ◇ Z) (fun _ => Equiv.prodAssoc ..)
    (h.par (BoundedSurj.one (X := Z))) using 2
  rw [glide_par h .one, glide_one]; rfl

private lemma pinhead_is_warm (F : ThermalInput) :
    (bitRegister F).Warm ∧ (bitRegister F).rate = 0 := by
  have h : (bitRegister F).HasRate 0 :=
    Safe.hasRate_zero _ (.of_forall fun _ => (le_refl (Fintype.card Bit : ℝ)))
  exact ⟨h.warm_pow ((ValuationType.allows_arch _).mpr (Fintype.card_pos (α := Bit)))
    (fun _ => ⟨1,(pow_one _).symm⟩), h.rate⟩

private lemma prelude {X Y : Safe F.b.arch} (Z : Safe F.b.arch)
    (g : ∀ t, X t → ComplexGL (Y t)) (h : BoundedSurj (Tube.blocks g)) :
    let w : X ◇ (Y ◇ Z) ⇝ X ◇ (Z ◇ Y) := idG ⨷ swapG
    let z := Tube.blocks (fun t x => (g t x).kronecker (1 : ComplexGL (Z t)))
    let z' := Tube.blocks (fun t x => (1 : ComplexGL (Z t)).kronecker (g t x))
    BoundedSurj z' ∧ glide z' = invG w ⨟ glide z ⨟ w := by
  intro w z z'
  let e t := (Equiv.refl (X t)).prodCongr (Equiv.prodComm (Y t) (Z t))
  have d : z' = Tube.rewire e z := by
    unfold z z'
    funext t
    ext x y
    rw [Tube.blocks, block_apply, kron_apply, Tube.rewire,
      wire_apply, Tube.blocks, block_apply, kron_apply, mul_comm]; rfl
  have a : w = AdmissibleGate.perm e := by
    unfold w
    rw [AdmissibleGate.PermTrace.perm_idG, AdmissibleGate.PermTrace.perm_swapG,
      AdmissibleGate.PermTrace.perm_par]
  rw [a, d, AdmissibleGate.PermTrace.perm_invG]
  exact certify_wire (X := X ◇ Y ◇ Z) (Y := X ◇ Z ◇ Y) (g := z) e (postlude Z g h).1

private lemma waltz [InterpolationSystem] [NegligiblePermutation] [Digit] [F.Policy]
    [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] (s : MatchedTapLaws) : IntegralVariation F where
  warm := pinhead_is_warm F
  shear e w C h := by
    intro g
    have lim : Tendsto (drift g) F.b.U (𝓝 0) := by
      refine squeeze_zero (drift_nonneg _) ?_ (by simpa using F.b.t_zero.mul_const C)
      intro i
      unfold g
      rw [drift_blocks]
      apply mul_le_mul_of_nonneg_left _ (F.b.t_pos i).le
      exact sd_le _ fun z => abs_pitch_le (norm_additive _ (h i z.1)) (by
        rw [← additive_neg]
        exact norm_additive _ ((norm_neg _).trans_le (h i z.1))) _
    exact ⟨light_of_tendsto lim, lim.limUnder_eq⟩
  bit {X} a {l} tap u g h := by
    obtain ⟨p,r⟩ := pinhead_is_warm F
    have e : diagonalTap (bitRegister F) u = diagonalTap (bitRegister F) l := by
      apply dist_eq_zero.mp
      rw [← sq_eq_zero_iff, diagonalTap, diagonalTap, bulb, bulb,
        Dome.dist_ghz_sq _ _ p le_rfl le_rfl, r, zero_div, zero_mul]
    rw [e]
    have t := (s F).1 X
    exact (t.control _ _ _ (t.common _ _ tap).1 _ p).matched g
      (fun _ _ _ e => congrArg _ e) h
  append := postlude
  prepend := prelude

public theorem Whole.of_prerequisites : Whole where
  drone _ _ _ _ := chorus
  pairing _ _ _ := waltz matchedTapLaws

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
