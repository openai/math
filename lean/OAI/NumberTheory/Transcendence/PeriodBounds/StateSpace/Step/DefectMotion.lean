module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Defect
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SliceBalanced
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FlagsDifference
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.DefectFinite

/-!
# Defect invariance and shear
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Debit

variable [Arena.Facts] [DefectLaw] [ActionFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped ENNReal
open Matrix

lemma balance {s : ℝ} (hs : 0 ≤ s) {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) :
    let h := fromBlocks g 0 0 g⁻¹
    ∀ x y : StateSpace A t (ι ⊕ ι), (x.act h).Ds s (y.act h) ≤ x.Ds s y := by
  refine TurnAux.balance
    (fun h => ∀ x y : StateSpace A t (ι ⊕ ι), (x.act h).Ds s (y.act h) ≤ x.Ds s y)
    ?_ ?_ ?_ ?_ hg
  · intro c x y
    refine le_of_tendsto' ((tendsto_D_restrict hs ..).comp (DigitBand.tendsto_shift c)) (fun B => ?_)
    rw [Function.comp_apply, tickDiag, restrict_ticks, restrict_ticks]
    exact (Debt.rewire ..).trans_le (D_restrict_le ..)
  · intro h unit x y
    refine le_of_tendsto' ((tendsto_D_restrict hs ..).comp tendsto_radial) (fun n => ?_)
    rw [Function.comp_apply, radial, restrict_int unit, restrict_int unit]
    exact (Debt.rewire ..).trans_le (D_restrict_le ..)
  · intro u v a b p q x y
    rw [act_mul a b, act_mul a b]
    exact (p _ _).trans (q x y)
  · intro u v hv l p x y
    have w (x : StateSpace A t (ι ⊕ ι)) : Tendsto (fun n => x.act (u n)) atTop (𝓝 (x.act v)) := by
      have lim := (continuousAt_act (v,x) hv).tendsto.comp
        (l.prodMk_nhds (tendsto_const_nhds (x := x)))
      exact lim
    let closed := (lowerSemicontinuous_Ds (A := A) (t := t) (ι := ι ⊕ ι) s).isClosed_preimage (x.Ds s y)
    have q := closed.mem_of_tendsto ((w x).prodMk_nhds (w y)) (.of_forall fun n => p n x y)
    exact q

variable [CoreFacts]

section
variable [DefectOpLaw]

/-- Cancel the auxiliary block by taking the infimum self-defect. -/
lemma act_le {s : ℝ} (hs : 0 ≤ s) {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (x y : StateSpace A t ι) :
    (x.act g).Ds s (y.act g) ≤ x.Ds s y := by
  have inf : (⨅ z : StateSpace A t ι, z.Ds s z) ≠ ∞ := by
    obtain ⟨z,hz⟩ := (dense_localized (A := A) (t := t) (ι := ι)).nonempty
    exact ((iInf_le (fun z : StateSpace A t ι => z.Ds s z) z).trans_lt (Ds_lt_top hs hz hz)).ne
  have inv : g⁻¹.det ≠ 0 := by simp [hg]
  apply (ENNReal.add_le_add_iff_right inf).mp
  rw [ENNReal.add_iInf (a := x.Ds s y)]
  refine le_iInf fun z => ?_
  have h := balance hs hg (x.tensor z) (y.tensor z)
  rw [act_tensor hg inv, act_tensor hg inv, Ds_tensor hs, Ds_tensor hs] at h
  exact (add_le_add le_rfl (iInf_le (fun z : StateSpace A t ι => z.Ds s z) (z.act g⁻¹))).trans h

lemma Ds_act {s : ℝ} (hs : 0 ≤ s) {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (x y : StateSpace A t ι) :
    (x.act g).Ds s (y.act g) = x.Ds s y := by
  have inv : g⁻¹.det ≠ 0 := by simp [hg]
  have l := act_le hs inv (x.act g) (y.act g)
  rw [← act_mul inv hg, ← act_mul inv hg, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),
    act_one, act_one] at l
  exact (act_le hs hg x y).antisymm l

end

open Rotor

omit [Arena.Facts] [DefectLaw] [ActionFacts] [CoreFacts] [A.FlagInterpolation] [A.Fold] in
lemma diff {X : Type} [AddCommGroup X] (x y : A X) :
    dist (run (diffChart X) (x ⊠ y)) (x ⊠ y) = Arena.displacement id y x := by
  let e : (X × X) ⇝ (X × X) := Equiv.prodComm X X
  have h : x ⊠ y = run e (y ⊠ x) := (run_swap ..).symm
  have g : e ⨟ diffChart X = shear id ⨟ e := by
    apply Equiv.ext; intro; rfl
  rw [h, ← run_seq, g, run_seq, dist_run, Arena.displacement]

variable [AmbientSpace.AmbientFacts] [TensorFacts] [CodeFacts]

omit [DefectLaw] in
lemma cost (x y : StateSpace A t ι) (B : DigitBand ι) :
    dist ((whirl x y).restrict (twice B)) ((x.tensor y).restrict (twice B)) ^ 2 ≤
      2 * t.width * Arena.D (x.restrict B) (y.restrict B) := by
  rw [restrict_whirl, restrict_tensor]
  let f := (sep B).symm.toEquiv
  let v := x.restrict B ⊠ y.restrict B
  change dist (run (diffChart _ ⨟ f) v) (run f v) ^ 2 ≤ _
  rw [run_seq, dist_run]
  unfold v
  rw [diff]
  exact Arena.displacement_sq_le id (caps_restrict B y).lower (caps_restrict B x).upper t.le

lemma shear_dist_sq {x y : StateSpace A t ι} (hx : x.Localized) (hy : y.Localized) :
    dist ((x.tensor y).act (Matrix.fromBlocks 1 1 0 1)) (x.tensor y) ^ 2 ≤
      2 * t.width * (x.D y).toReal := by
  let g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 1 0 1
  have hg : g.det ≠ 0 := by simp [g]
  have e : diffMat ι ℝ * g = 1 := by simp [g,diffMat,fromBlocks_multiply]
  rw [← (isometry_act Rotor.det_ne).dist_eq, ← act_mul Rotor.det_ne hg, e, act_one,
    dist_comm, ← isometry_val.dist_eq]
  refine le_of_tendsto_of_tendsto'
    (((tendsto_rho (whirl x y)).dist (tendsto_rho (x.tensor y))).pow 2)
    ((tendsto_real_D_rho le_rfl hx hy).const_mul _) (fun n => ?_)
  rw [(AmbientSpace.isometry_embed _).dist_eq, neg_zero, A.shift_zero]
  exact cost x y (radial n)

end Debit

theorem DefectActionLaw.of_prerequisites [Arena.Facts] [DefectLaw] [ActionFacts]
    [DefectOpLaw] [AmbientSpace.AmbientFacts] [CoreFacts] [TensorFacts] [CodeFacts] : DefectActionLaw where
  Ds_act := Debit.Ds_act
  shear_dist_sq := Debit.shear_dist_sq

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
