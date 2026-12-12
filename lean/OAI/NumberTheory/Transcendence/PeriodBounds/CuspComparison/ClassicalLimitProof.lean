module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalLimit
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropCross


public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp
open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT ThetaGates GateCosts Filter
open scoped Alphabet NNReal MatrixGroups

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  [F.Admit Bool] (l : Level) [Alphabet l.S] [Alphabet l.A]

private lemma shuffle_one : shuffle F l 1 = idG := by
  have h : F.oldMap (1 : Equiv.Perm l.S) = idG := F.umber.wrap.map_id _
  rw [shuffle, h, par_id_id, par_id_id]

private lemma shuffle_mul (g h) :
    shuffle F l (g * h) = shuffle F l h ⨟ shuffle F l g := by
  have H : F.oldMap (g * h) = F.oldMap h ⨟ F.oldMap g := F.umber.wrap.map_trans h g
  unfold shuffle
  rw [par_seq_par, par_seq_par, seq_id, seq_id, H]

private lemma travel (e x) : transport F l e x = run (shuffle F l e) x := by
  have ex : ∃ t : Equiv.Perm l.S →* (box F l ≃ᵢ box F l),
      ∀ e x, t e x = run (shuffle F l e) x := by
    refine ⟨{
      toFun := fun g => {
        toFun := run (shuffle F l g)
        invFun := run (invG (shuffle F l g))
        left_inv := run_inv _
        right_inv := run_inv' _
        isometry_toFun := isometry_run _
      }
      map_one' := IsometryEquiv.ext fun a => ?_
      map_mul' := fun g h => IsometryEquiv.ext fun a => ?_
    }, fun _ _ => rfl⟩
    · change run (shuffle F l 1) a = a
      rw [shuffle_one, run_id]
    · change run (shuffle F l (g*h)) a = run (shuffle F l g) (run (shuffle F l h) a)
      rw [shuffle_mul, run_seq]
  exact Classical.epsilon_spec ex e x

private lemma switch : IsometricDigitMaps F l where
  isometry :=
    (isometry_pack_right _).comp ((isometry_pack_right _).comp F.R.toRecord.isometry_embed)
  w := by
    have h := Reel.instPreservesInterpolationRep (X := F.sea.Lake)
    have ha := PreservesInterpolation.wMap_pack (self := h) (A := F.old l.S) (B := F.fresh Bool)
    have hb := PreservesInterpolation.wMap_pack (self := h) (A := F.old l.S ◇ F.fresh Bool) (B := F.old l.A)
    exact (StateCross.wMap_right hb _).comp <| (StateCross.wMap_right ha _).comp F.R.wMap_embed
  transport_eq := travel F l
  shelf e a := by
    rw [travel, shuffle, shelve, shelve, run_par, run_par, run_id, run_id, F.R.embed_run]
  wet e := by
    rw [show (transport F l e : box F l → box F l) = _ from funext (travel F l e)]
    have h' := Reel.instPreservesInterpolationRep (X := F.sea.Lake)
    have h := PreservesInterpolation.wMap_run (self := h') (shuffle F l e)
    exact h

private lemma strict (e) : Reel.Strict (shuffle F l e) := by
  have h : Reel.Strict (F.oldMap e) := Reel.strict_ok
  intro n
  exact ((h n).par Reel.Square.id).par Reel.Square.id

-- As ThetaGates.Radio.read_equiv (already-reduced shift)
private def decoder (b : ThetaGates.Frame) (s : l.F → l.A) :
    l.F × l.A ≃ l.S :=
  (Equiv.prodCongrRight fun f => Equiv.subRight (s f)).trans (l.split b).symm

variable (n : ℕ) [Alphabet l.F]

section
omit [F.Admit Bool]
private lemma split (b : ThetaGates.Frame) (s : l.F → l.A) (D : ℝ≥0) :
    F.meter n (mark l b s) (-D) 0 1 =
      F.display n (decoder l b s) (F.flask n l.F (-D) 0) (F.flask n l.A (-D) 1) := by
  have h := F.k_mono (neg_nonpos.mpr D.coe_nonneg)
  have k := F.k_mono (show (0:ℝ) ≤ 1 from zero_le_one)
  have e := (F.skein.run_read (F.sites n) (decoder l b s) Prod.snd h k).symm
  rw [F.skein.read_snd _ _ _ h k] at e
  exact e

private lemma unpack (b) (D : ℝ≥0) (s : l.F → l.A) :
    focus F l n b (F.classic n Bool D s ⊠ F.blank n l.A D) =
      litPage F l n D (mark l b s) := by
  rw [litPage, split, focus, ThermalInput.classic, ThermalInput.display, run_par, run_id]
  congr 1
  state_circuit
  hatch!
  intro i v
  rfl

omit [Fact (FlagTests.FlagTemplateLaws F.C)] [Alphabet l.S] [Alphabet l.A] [Alphabet l.F] in
private lemma route (γ : SL(2,ℤ)) (b b' x) :
    turn F l n (LPerm _ γ) (focus F l n b x) =
      focus F l n b' (run (F.mapG n (l.faceChange b b' γ) ⨷ idG) x) := by
  unfold turn focus
  rw [← run_seq, ← run_seq, par_seq_par, par_seq_par]
  congr 2
  hatch!
  intro _ v
  refine Prod.ext ?_ (by rfl)
  funext j
  change LPerm _ γ (((l.unpack b).symm (v j)).1) =
    ((l.unpack b').symm (l.faceChange b b' γ (v j))).1
  simp [Level.faceChange]

private lemma bound (b) (D : ℝ≥0) (s : l.F → l.A) :
    dist (litPage F l n D (mark l b s)) (basePage F l n D) =
      F.unit n * √(width l.A) := by
  rw [litPage, basePage, dist_pack_right, dist_pack_right, split, ThermalInput.display,
    ← F.map_flask n (decoder l b s), dist_run, ← F.zip_flask, dist_run, dist_pack_left]
  have h := neg_nonpos.mpr D.coe_nonneg
  refine (sq_eq_sq₀ dist_nonneg
    (mul_nonneg (F.unit_pos _).le (Real.sqrt_nonneg _))).mp ?_
  rw [F.dist_flask_sq _ _ (h.trans zero_le_one) h, mul_pow,
    Real.sq_sqrt (width_nonneg _)]
  simp

end

omit [Alphabet l.F] in
private lemma offset (j) :
    dist (basePage F l n (depth F j)) (((carton F l).obj n).o j) =
      F.unit n * √(2 * width Bool) := by
  rw [basePage, ThermalInput.blank, show -(depth F j : ℝ) = F.bottom j from neg_neg _]
  change dist _ (((F.flask n l.S (F.bottom j) 0 ⊠ Dome.o _ _ _) ⊠
    F.flask n l.A (F.bottom j) 0)) = _
  rw [dist_pack_right, dist_pack_left, ← F.flask_zero]
  refine (sq_eq_sq₀ dist_nonneg
    (mul_nonneg (F.unit_pos _).le (Real.sqrt_nonneg _))).mp ?_
  rw [F.dist_flask_sq _ _ le_rfl le_rfl, mul_pow,
    Real.sq_sqrt (mul_nonneg (by norm_num) (width_nonneg _))]
  ring

private lemma law : FocusLaws F l n where
  w b := by
    unfold focus
    exact PreservesInterpolation.wMap_run _
  isometry b := by
    unfold focus
    exact isometry_run _
  route := route F l n
  unpack := unpack F l n
  knot_bound := bound F l n
  offset := offset F l n
  lit q := by
    simp only [shelve, litPage, ThermalInput.blank,
      show ∀ j, -(depth F j : ℝ) = F.bottom j from fun _ => neg_neg _]
    have h := ((F.R.toRecord.paint_read_of_nonneg n q zero_le_one).pack
      (F.paint_tile Bool n 1 1)).pack (F.paint_beam l.A n 0)
    exact h
  pilot := by
    simp only [shelve, basePage, ThermalInput.blank,
      show ∀ j, -(depth F j : ℝ) = F.bottom j from fun _ => neg_neg _]
    have h := ((F.R.toRecord.paint_anchor l.S n 0).pack
      (F.paint_tile Bool n 1 1)).pack (F.paint_beam l.A n 0)
    exact h
  roll h e := by
    rw [travel]
    unfold turn
    have u := h.act (strict F l e) (Nat.zero_le _)
    exact u

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp
open Filter
open scoped Alphabet

theorem of_prerequisites : DigitLimitLaws where
  digitize l i j h k := by
    unfold ThetaGates.Level.F ThetaGates.Level.A
    rw [k, h]
    exact ⟨inferInstance, inferInstance⟩
  bit F _ := by
    apply F.admit_two Bool
    let := Mask.baseTwo
    show Alphabet Bool
    exact ⟨1, by change Nat.card Bool = 2 ^ 1; simp⟩
  infinity F := tendsto_atTop.2 fun x =>
    (F.bottom_le (-x)).mono fun _ h => le_neg.mpr h
  supplies F _ _ _ l _ _ _ := ⟨switch F l, fun n => law F l n⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp
