module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Relative
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.DirectSum
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.LatticeSpectra
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Representatives
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Operations
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.WireEstimates

/-!
# Stacking in Hall

Direct sums, relative law and equal-sector behavior under packing.
Compares/adapts earlier `Schanuel.Presentation.CellSum` (+ metric here).
Arrow naturality on good presentations as in OperatorBounds Greave;
recover stacked blocks via sector inclusions and volume.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel
open Presentation ShiftedLattice Circuit Matrix
open MeasureTheory CentroidCosts
open scoped NNReal Kronecker

variable {ι : Type} {C : PriceSystem ι} {σ : Kind}

lemma stack_zeroPt [Hot] (C : PriceSystem ι) (X Y : Reg ι) :
    stack (zeroPt C X) (zeroPt C Y) = zeroPt C (X.sum Y) := by
  have l : C.Width (X.sum Y).bulk X := Cap.fits_iff.mpr (fits_inl ..)
  have r : C.Width (X.sum Y).bulk Y := Cap.fits_iff.mpr (fits_inr ..)
  simp only [stack, ← AtomicWire.origin, PriceSystem.originLat]
  rw [AtomicWire.wireLat_rescale C _ l, AtomicWire.wireLat_rescale C _ r, C.sum_wireLat]

lemma Settled.stacked [Hot] {X Y : Reg ι} {x : Ground C X} {y : Ground C Y}
    (hx : Settled σ x) (hy : Settled σ y) : Settled σ (stack x y) :=
  hx.stack_of_same hy ((stack_zeroPt C X Y) ▸ same_stack hx.same hy.same)

namespace Zone

variable [ClosureTheory] {X Y : Safe C.mood} (x x' : Zone σ C X) (y y' : Zone σ C Y)

def plus : Zone σ C (X.sum Y) :=
  ofSettled _ (x.settled.stacked y.settled)

lemma val_plus : (x.plus y).val = stack x.val y.val := by rfl

lemma call_plus (t : ℝ) :
    call (x.plus y) (x'.plus y') t =
      call x x' t * C.ratio X.bulk (X.sum Y).bulk +
      call y y' t * C.ratio Y.bulk (X.sum Y).bulk := by
  rw [← liftH_inj (H := OAI.Analysis.RealGerm C.ultra), liftH_call, map_add, val_plus, val_plus,
    stack, stack, AmbientLattice.call_sum, AmbientLattice.call_rescale _ (x.liftH_call x' t).symm,
    AmbientLattice.call_rescale _ (y.liftH_call y' t).symm]
  rfl

lemma vol_plus : vol (x.plus y) =
      vol x * C.ratio X.bulk (X.sum Y).bulk +
      vol y * C.ratio Y.bulk (X.sum Y).bulk := by
  rw [← liftH_inj (H := OAI.Analysis.RealGerm C.ultra), liftH_vol, map_add, val_plus, stack,
    AmbientLattice.vol_sum, AmbientLattice.vol_rescale _ x.liftH_vol.symm, AmbientLattice.vol_rescale _ y.liftH_vol.symm]
  rfl

lemma ratio_add (C : PriceSystem ι) (X Y : Safe C.mood) :
    C.ratio X.bulk (X.sum Y).bulk + C.ratio Y.bulk (X.sum Y).bulk = 1 := by
  let x := zoneO .good C X
  let y := zoneO .good C Y
  simpa [call_self] using (call_plus x x y y (-1)).symm

lemma ratio_half (C : PriceSystem ι) (X : Safe C.mood) :
    C.ratio X.bulk (X.sum X).bulk = 1/2 := by linarith [ratio_add C X X]

lemma relative_plus : relative (x.plus y) (x'.plus y') =
    (C.ratio X.bulk (X.sum Y).bulk).toNNReal • relative x x' +
    (C.ratio Y.bulk (X.sum Y).bulk).toNNReal • relative y y' := by
  have l : 0 ≤ C.ratio X.bulk (X.sum Y).bulk := (fits_inl ..).ratio_nonneg
  have r : 0 ≤ C.ratio Y.bulk (X.sum Y).bulk := (fits_inr ..).ratio_nonneg
  symm
  refine @eq_relative _ _ _ _ _ _ _ ⟨?_⟩
    ((integrable_relative x x').smul_measure_nnreal.add_measure
      (integrable_relative y y').smul_measure_nnreal) ?_
  · simp
    exact_mod_cast show _ from (Real.toNNReal_add l r).symm.trans (by rw [ratio_add, Real.toNNReal_one])
  · funext t
    rw [call_plus, ← curve_relative, ← curve_relative (x:=y)]
    unfold curve
    rw [integral_add_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    · simp [NNReal.smul_def, l, r, mul_comm]
    all_goals exact (integrable_excess (integrable_relative ..) _).smul_measure_nnreal

lemma dist_sq_plus : dist (x.plus y) (x'.plus y') ^ 2 =
    dist x x' ^ 2 * C.ratio X.bulk (X.sum Y).bulk +
    dist y y' ^ 2 * C.ratio Y.bulk (X.sum Y).bulk := by
  rw [← second_relative, relative_plus, integral_add_measure,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, second_relative, second_relative]
  · rw [NNReal.smul_def, NNReal.smul_def,
      Real.coe_toNNReal _ (fits_inl ..).ratio_nonneg, Real.coe_toNNReal _ (fits_inr ..).ratio_nonneg,
      smul_eq_mul, smul_eq_mul]
    ring
  all_goals exact (integrable_sq_relative ..).smul_measure_nnreal

@[fun_prop] lemma continuous_plus {T : Type*} [TopologicalSpace T]
    {x : T → Zone σ C X} {y : T → Zone σ C Y} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun z => (x z).plus (y z) := by
  refine continuous_iff_continuous_dist.mpr ?_
  conv => arg 1; ext; rw [← Real.sqrt_sq dist_nonneg, dist_sq_plus]
  fun_prop

end Zone

namespace Hall

variable [OperatorBounds] {X Y Z : Safe C.mood}

/-- Hall base-scale arrow at target bulk. -/
private def Sends (x : Hall C X) (y : Hall C Y) (M : Mats Y.toFrame X) : Prop :=
  ∃ p : C.Fits X.bulk Y.bulk, (x.val.rescale p).Arrow y.val M

private lemma sends_run (x : Hall C X) (g : X ⇝ Y) :
    Sends x (run g x) g.mat := by
  refine ⟨Pace.fits_of_eq g.twist.bulk_eq, ?_⟩
  rw [val_run]
  exact AmbientLattice.arrow_push ..

private lemma Sends.comp {x : Hall C X} {y : Hall C Y} {z : Hall C Z}
    {M : Mats Z.toFrame Y} {N : Mats Y.toFrame X}
    (h : Sends y z M) (k : Sends x y N) :
    Sends x z (fun i => M i * N i) := by
  obtain ⟨p,h⟩ := h; obtain ⟨q,k⟩ := k
  have h := h.comp (k.rescale p)
  rw [AmbientLattice.rescale_rescale] at h
  exact ⟨_,h⟩
-- As for parallel gate actions in OperatorBounds Greave.
private lemma sends_pack (x : Hall C X) (y : Hall C Y) (z : Hall C Z)
    (hx : x.val.Good) (hy : y.val.Good) (hz : z.val.Good)
    {M : Mats Z.toFrame Y} (h : Sends y z M) :
    Sends (x ⊠ y) (x ⊠ z) (fun i => (1 : Matrix (X i) (X i) ℂ) ⊗ₖ M i) := by
  obtain ⟨s,h⟩ := h
  refine ⟨?_,?_⟩
  · change C.Fits (X.toReg.prod Y).bulk (X.toReg.prod Z).bulk
    rw [Reg.bulk_prod, Reg.bulk_prod]
    exact Pace.Fits.mul (Pace.fits_of_eq rfl) s
  obtain ⟨p,hp,ep⟩ := hx; obtain ⟨q,hq,eq1⟩ := hy; obtain ⟨r,hr,er⟩ := hz
  rw [val_pack x y hp hq ep.symm eq1.symm, val_pack x z hp hr ep.symm er.symm,
    ← Scroll.lat_rescale]
  have t := Pace.fits_of_eq (P := C.toPace) (X.toReg.bulk_prod Z).symm
  change AmbientLattice.Arrow (((p.prod (q.rescale s)).rescale t).lat C)
    (((p.prod r).rescale t).lat C) _
  rw [Scroll.lat_rescale, Scroll.lat_rescale]
  apply AmbientLattice.Arrow.rescale
  apply (hp.accurate C (hq.rescale s)).arrow (AmbientLattice.arrow_one _)
  rwa [Scroll.lat_rescale, eq1, er]

private lemma sends_sector (x : Hall C X) (hx : x.val.Good) (b : ∀ i, Y i) :
    Sends x (x ⊠ hallO C Y) (fun i => (probe (fun a => (a,b i)))ᵀ) := by
  let u : Safe C.mood := unitR
  have p : C.Fits u.bulk Y.bulk := by
    refine Pace.fits_of_le fun i => ?_
    change (Fintype.card Unit : ℝ) ≤ Fintype.card (Y i)
    exact_mod_cast (show Fintype.card Unit ≤ _ by simpa [Nat.succ_le_iff] using Fintype.card_pos (α := Y i))
  have h : Sends (hallO C u) (hallO C Y) (fun i => (probe (fun _ => b i))ᵀ) := by
    have := AtomicWire.zeroPt_arrow C u Y p (M := fun i => (probe (fun _ => b i))ᵀ) (r := 0)
      (.of_on (.of_forall fun i => by
        rw [zero_div, Real.exp_zero]
        exact (C.fire.probeOn (fun a d _ => rfl)).transpose))
    rw [shift_zero] at this
    exact ⟨_,this⟩
  have k := sends_pack x _ _ hx (good_zeroPt ..) (good_zeroPt ..) h
  have l := sends_run x (invG rightG)
  rw [show run (invG rightG) x = x ⊠ hallO C u from
    (congrArg (run (invG rightG)) (run_right x).symm).trans (run_inv ..)] at l
  convert k.comp l using 1
  funext i
  rw [show (invG (rightG (A := X))).mat i = ((Equiv.prodPUnit _).symm.pmat ℂ) from rfl, Equiv.mul_pmat]
  ext ⟨a,d⟩ v
  simp [kroneckerMap_apply, probe_apply, Matrix.one_apply, Equiv.prodPUnit,
    eq_comm, ← ite_and, and_comm]

local notation "B" => Safe.const C.mood Bool

lemma run_sector (f g : X ⇝ Y) (h : X ◇ B ⇝ Y.sum Y)
    (hl : ∀ i, (h.mat i).submatrix id (fun a => (a,false)) = fromRows (f.mat i) 0)
    (hr : ∀ i, (h.mat i).submatrix id (fun a => (a,true)) = fromRows 0 (g.mat i))
    (x : Hall C X) :
    run h (x ⊠ hallO C B) = (run f x).plus (run g x) := by
  induction x using Zone.induction with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | valid x hx =>
    symm
    apply eq_of_le_of_vol
    · have k (g : X ⇝ Y) : Sends (run g x) x (invG g).mat := by
        have l := sends_run (run g x) (invG g)
        rwa [run_inv] at l
      replace k (g : X ⇝ Y) (b : Bool) :=
        (((sends_run _ h).comp (sends_sector (Y := B) x hx fun _ => b)).comp
          (k g)).choose_spec
      change stack _ _ ≤ (run h (x ⊠ hallO C B)).val
      rw [stack, AmbientLattice.sum_le]
      refine ⟨(k f false).congr (.of_forall fun i => ?_), (k g true).congr (.of_forall fun i => ?_)⟩
      · rw [mul_probe, hl, fromRows_mul, AdmissibleGate.mat_invG, AdmissibleGate.forward, Matrix.zero_mul]
      · rw [mul_probe, hr, fromRows_mul, AdmissibleGate.mat_invG, AdmissibleGate.forward, Matrix.zero_mul]
    · rw [Zone.vol_plus, Zone.ratio_half]
      simp only [LatticeAction.vol_run, LatticeAction.vol_pack, hallO, vol_zoneO]
      exact le_of_eq (by ring)

local notation "perm" => AdmissibleGate.perm (X := X) (Y := Y)
local notation "both" => AdmissibleGate.perm (X := X ◇ B) (Y := Y ◇ B)

lemma dist_sq_sector
    (α β : Bool → ∀ i, X i ≃ Y i)
    (α' β' : ∀ i, X i × Bool ≃ Y i × Bool)
    (hα : ∀ i a b, α' i (a,b) = (α b i a,b))
    (hβ : ∀ i a b, β' i (a,b) = (β b i a,b))
    (x y : Hall C X) :
    dist (run (both α') (x ⊠ hallO C B)) (run (both β') (y ⊠ hallO C B)) ^ 2 =
      (dist (run (perm (α false)) x) (run (perm (β false)) y) ^ 2 +
       dist (run (perm (α true)) x) (run (perm (β true)) y) ^ 2) / 2 := by
  let t : Y ◇ B ⇝ Y.sum Y := AdmissibleGate.perm fun _ =>
    (Equiv.prodComm ..).trans (.boolProdEquivSum _)
  have k (α : Bool → ∀ i, X i ≃ Y i)
      (α' : ∀ i, X i × Bool ≃ Y i × Bool)
      (hα : ∀ i a b, α' i (a,b) = (α b i a,b)) (x : Hall C X) :
      run t (run (both α') (x ⊠ hallO C B)) =
        (run (perm (α false)) x).plus (run (perm (α true)) x) := by
    rw [← run_seq]
    apply run_sector <;>
      (intro i; rw [AdmissibleGate.mat_seq,
        AdmissibleGate.mat_perm, AdmissibleGate.mat_perm, ← Equiv.pmat_trans];
       ext (a|a) b) <;>
      simp [Equiv.pmat_apply, Equiv.symm_apply_eq, hα, Equiv.boolProdEquivSum]
  rw [← dist_run t, k α α' hα, k β β' hβ, Zone.dist_sq_plus, Zone.ratio_half]
  ring

end Hall

end OAI.NumberTheory.Transcendence.PeriodBounds
