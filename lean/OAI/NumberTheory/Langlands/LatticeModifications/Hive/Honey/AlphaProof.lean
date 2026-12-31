module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Alpha
import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.AlphaDip
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.BridgeFrame
import OAI.NumberTheory.Langlands.Witt.FrobFixed

/-!
# Split frames and the stiff mixer
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey

open ArithmeticGeometry.Langlands

open Matrix Period FieldSetup Rep

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

open _root_.OAI.NumberTheory.Langlands.Witt
open scoped Laurent.PAdic

private lemma probes (l m : S.Scope p) (σ : S.Emb) (hs : l.theta = 1)
    (hne : l.τ.comp σ ≠ m.τ.comp σ) :
    l.above σ ≠ m.above σ := by
  intro e
  apply hne
  ext x
  change l.τ (σ x) = m.τ (σ x)
  obtain ⟨c, hc⟩ := (Laurent.frob_fixed_iff (l.sender (σ x))).mp (by rw [l.frob_sender, hs]; rfl)
  have h : algebraMap _ (l.above σ).val.Comp c = algebraMap F _ x := by
    apply (l.sound σ).injective
    change l.sound σ _ = l.sound σ _
    rwa [AlgHom.commutes, l.sound_rat]
  rw [e] at h
  apply (algebraMap _ (Cp p)).injective
  rw [← l.theta_sender, ← m.theta_sender, ← hc, ← m.sound_rat, ← h,
    (m.sound σ).commutes]

-- Integral frames for these scalars, as in FieldSetup.Scope.BridgeFrame.
private lemma integer (x : CpUnram p) (hx : ‖x‖ ≤ 1) (d : ℝ) :
    Fr.IsInt d (CpUnram.toFrame p x) := by
  let y : unitBall (CpUnram p) := ⟨x, hx⟩
  refine ⟨CpUnram.toAinf p y, ?_⟩
  change (CpUnram.toFrame p) y - _ ∈ _
  rw [CpUnram.frame_toAinf, sub_self]
  exact zero_mem _

private lemma split_comb (l : S.Scope p) (σ : S.Emb)
    (z : Fˣ) (hm : Mild p (z : F)) (b : Bool)
    (hb : b = false → Low (l.above σ) z) :
    Splitter (comb S z) l σ b where
  diagonal := by
    let u := CpUnram.toFrame p
    let c (e : S.Emb) := Units.map u.toMonoidHom
      (Units.map l.sender (Units.map e.toMonoidHom z))
    have int (e) (x : (l.above e).val.Comp) (h : ‖x‖ ≤ 1) :
        ∀ d, Fr.IsInt d (u (l.sound e x)) := integer _
      ((l.isometry_sound e).norm_map_of_map_zero (map_zero _) _ |>.trans_le h)
    refine ⟨c, ?_, fun e => ?_, fun hf => ?_⟩
    · let T := GeneralLinearGroup.map (n := S.Main) l.tube.toRingHom
      have h : T (shadow S l.v.val.Comp z) = Fr.rat (castQ _ (comb S z)) := by
        rw [← map_shadow S (algebraMap ℚ_[p.val] _)]
        ext i j
        exact l.tube.commutes _
      have k := congrArg T (shadow_beam_map S (algebraMap _ l.v.val.Comp) z)
      rw [map_mul, map_mul, h, map_gdiag] at k
      rw [l.Bf_tube, Bv, k, mul_inv_cancel_right, val_gdiag]
      rfl
    · change ∀ d, Fr.IsInt d (u (l.sender (e z)))
      rw [← l.sound_rat]
      exact int _ _ (hm _)
    · let x : (l.above σ).val.Comp := algebraMap F _ z / p.val
      have hp : (p.val : (l.above σ).val.Comp) ≠ 0 := by
        exact_mod_cast p.property.ne_zero
      have hx : ‖x‖ ≤ 1 := by
        dsimp only [x]
        rw [norm_div]
        exact (div_le_one (norm_pos_iff.mpr hp)).mpr (lt_min_iff.mp (hb hf)).2.le
      have eq : algebraMap F _ z = p.val * x := (mul_div_cancel₀ _ hp).symm
      refine ⟨_, ?_, int σ x hx⟩
      change u (l.sender (σ z)) = _
      rw [← l.sound_rat, eq, map_mul, map_mul, map_natCast, map_natCast]
  commute X := comb_Wp_comm S p z X.h

public theorem alphaProof : AlphaLaw := by
  intro F _ _ S p l σ hθ hne
  obtain ⟨z, w, hadd, hc, hz, hw, ht, hf⟩ :=
    dip S _ _ (probes _ _ σ (hθ true) hne)
  exact ⟨comb S z, {
    split := fun x => split_comb _ σ z hz x (by rintro rfl; exact hf)
    other := ⟨_, comb_add S z w hadd, split_comb _ σ w hw _ (fun _ => ht)⟩
    donor := fun X => wax_donor X z (comb_whole S p z hz)
    away := fun X d e q _ hq => wax_away X z hc d e ⟨q, Fact.out⟩ hq
    arch := fun _ d e => ⟨_, fun X => wax_arch X z d e⟩
  }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey
