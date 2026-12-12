module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellAction
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Balance
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.LatticeMaps

/-!
# The action on cells

First work on the entire thermal floor of a register. The volume change
vanishes: on tight gates use origin invariance together with contraction
of gaps; on scored diagonals, use the exact determinant rule.
Moreover the action preserves the finite-distance component. Again the
only challenge is scored diagonals: by phase matching the call is exactly
the ultralimit of hinges, hence is integrable.
-/

@[expose] public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {W : Env ι} {A B C : ThermalReg W.thermalScale} [Sound]


lemma vol_act_dial {s} (h : Admissible W.U A.toFrame s) (x : Floor W A) :
    vol ((dial A h).act x) = vol x := by
  rw [act, Lat.rescale_self, Lat.vol_gl, add_eq_left]
  apply trim_zero
  refine h.center.congr fun i => ?_
  rw [mat_dial, expDiag, det_diagonal, norm_prod]
  simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [Real.log_prod (fun _ _ => (Real.exp_pos _).ne'), Finset.mul_sum,
    Finset.expect_eq_sum_div_card, Finset.card_univ]
  simp only [Real.log_exp]
  change _ = (∑ j, W.t i * (s i j / W.t i)) / _
  simp only [mul_div_cancel₀ _ (W.t_pos i).ne']
  rfl

lemma act_id (x : Floor W A) : (idG : A ⇝ A).act x = x := by
  rw [act, Lat.rescale_self]
  exact x.push_one

lemma act_seq (d : A ⇝ B) (e : B ⇝ C) (x : Floor W A) :
    (d ⨟ e).act x = e.act (d.act x) := by
  unfold act
  rw [Lat.rescale_push, Lat.rescale_rescale, Lat.push_push]

lemma act_shift (d : A ⇝ B) (x : Floor W A) (r : ℝ) :
    d.act (shift x r) = shift (d.act x) r := by
  unfold act
  rw [Lat.rescale_shift, Lat.push_shift]

lemma gap_act_le (d : A ⇝ B) (x y : Floor W A) :
    gap (d.act x) (d.act y) ≤ gap x y := by
  unfold act
  refine (Lat.gap_push ..).trans ?_
  suffices ∀ (d e : Bulk ι) (f : W.Fits d e), d = e → ∀ x y : Lat W d A.toFrame,
      gap (x.rescale f) (y.rescale f) ≤ gap x y from this _ _ _ d.bulk_eq x y
  rintro _ _ _ rfl _ _
  simp

lemma act_origin_le (d : A ⇝ B) (r : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in W.U, ‖d.mat i‖ ≤ Real.exp ((r + ε) / W.t i)) :
    d.act (origin W A) ≤ shift (origin W B) r := by
  apply Lat.push_le.mpr
  refine Floor.arrow_origin (W := W) A B _ ?_
  intro s hs
  simpa only [add_sub_cancel] using h (s-r) (by linarith)

lemma act_scalar (d : A ⇝ B) (x : Floor W A) (r : ℝ) (α : ι → ℂ)
    (h : ∀ᶠ i in W.U, ‖α i‖ ≤ Real.exp (r / W.t i)) :
    (x.rescale (Pace.fits_of_eq d.bulk_eq)).Arrow (shift (d.act x) r)
      (fun i => α i • d.mat i) := by
  exact (Lat.arrow_push _ _ d.mat d.surj).smul (h.mono fun _ hi => ⟨_,hi,rfl⟩)

lemma act_span (d g h k : A ⇝ B) (r s t : ℝ)
    (H : ∀ᶠ i in W.U, ∃ α β γ : ℂ,
      ‖α‖ ≤ Real.exp (r / W.t i) ∧
      ‖β‖ ≤ Real.exp (s / W.t i) ∧
      ‖γ‖ ≤ Real.exp (t / W.t i) ∧
      d.mat i = α • g.mat i + β • h.mat i + γ • k.mat i)
    (x : Floor W A) :
    d.act x ≤ shift (g.act x) r ⊔ shift (h.act x) s ⊔ shift (k.act x) t := by
  obtain ⟨I,m,H⟩ := eventually_iff_exists_mem.mp H
  choose! α β γ ha hb hc e using H
  have a := act_scalar g x r α (mem_of_superset m (fun _ => ha _))
  have b := act_scalar h x s β (mem_of_superset m (fun _ => hb _))
  have c := act_scalar k x t γ (mem_of_superset m (fun _ => hc _))
  exact Lat.push_le.mpr ((((a.post le_sup_left).add (b.post le_sup_right)).post le_sup_left).add
    (c.post le_sup_right) |>.congr (mem_of_superset m fun _ hi => (e _ hi).symm))

lemma act_inv (d : A ⇝ B) (x : Floor W A) :
    (invG d).act (d.act x) = x := by
  rw [← act_seq, self_seq_inv, act_id]

lemma act_inv' (d : A ⇝ B) (x : Floor W B) :
    d.act ((invG d).act x) = x := by
  rw [← act_seq, inv_seq_self, act_id]

lemma gap_act (d : A ⇝ B) (x y : Floor W A) :
    gap (d.act x) (d.act y) = gap x y := by
  refine (gap_act_le ..).antisymm ?_
  simpa only [act_inv] using gap_act_le (invG d) (d.act x) (d.act y)

lemma call_act (d : A ⇝ B) (x y : Floor W A) (r : ℝ) :
    call (d.act x) (d.act y) r = call x y r := by
  rw [call, ← act_shift, gap_act, call]

lemma act_le_act_iff (d : A ⇝ B) (x y : Floor W A) :
    d.act x ≤ d.act y ↔ x ≤ y := by
  rw [← gap_eq_zero, ← gap_eq_zero, gap_act]

lemma act_origin_tight_le (d : A ⇝ B) (h : Tight W.U W.t d.mat) :
    d.act (origin W A) ≤ origin W B := by
  simpa only [shift_zero] using act_origin_le d 0 (by simpa [Tight] using h)

lemma act_origin_tight (d : A ⇝ B)
    (h : Tight W.U W.t d.mat) (k : Tight W.U W.t d.back) :
    d.act (origin W A) = origin W B := by
  refine (act_origin_tight_le d h).antisymm ?_
  rw [← act_le_act_iff (invG d), act_inv]
  exact act_origin_tight_le _ k

lemma vol_act (d : MatrixIso A B) (x : Floor W A) :
    vol (d.act x) = vol x := by
  induction d using MatrixIso.induction with
  | @tight A B d h k =>
    have v := gap_sub_gap (d.act x) (d.act (origin W A))
    rwa [gap_act, gap_act, gap_sub_gap, act_origin_tight d h k,
      vol_origin, vol_origin, sub_zero, sub_zero, eq_comm] at v
  | diag A h => exact vol_act_dial h x
  | seq d e ih ik => rw [act_seq, ik, ih]

lemma matching_origin (A : ThermalReg W.thermalScale) :
    Matching (fun d : A ⇝ A => d.act (origin W A)) where
  phases f h g := by
    rw [act_seq, eq_of_le_of_vol
      (act_origin_tight_le (phase A f h) (.unitary _ _ (phase_rot A f h))) (vol_act ..).ge]
  add d g h s t e := (act_span d g h h s t t (.of_forall fun i =>
    ⟨_,_,0, by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le],
      by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le],
      by rw [norm_zero]; exact (Real.exp_pos _).le,
      (e i).trans (by rw [zero_smul, add_zero])⟩) _).trans (sup_le le_rfl le_sup_right)

lemma thin_dial {s} (h : Admissible W.U A.toFrame s) :
    Thin (origin W A) ((dial A h).act (origin W A)) := by
  have hlim (r : ℝ) : ∃ x : ℝ,
      Tendsto (fun i => 𝔼 j, max (s i j - r) 0) W.U (𝓝 x) ∧
      call (origin W A) ((dial A h).act (origin W A)) r = liftH x := by
    obtain ⟨c,k,l,e⟩ := (matching_origin A).floor h r
    rw [act_id] at e
    refine ⟨c-r,l,?_⟩
    rw [call, gap, e, Floor.vol_shift, Floor.vol_shift, vol_act,
      add_sub_add_left_eq_sub, liftH_ht, map_sub]
  choose f l e using hlim
  have hl : HingeLaw W.U s f := ⟨l,h.bdd⟩
  exact ⟨f, hl.integrable 0, fun r _ => (e r).le⟩

lemma thin_act (d : A ⇝ B) {x y : Floor W A} (h : Thin x y) :
    Thin (d.act x) (d.act y) := by
  simpa [Thin, call_act]

lemma thin_origin (d : MatrixIso A B) :
    Thin (origin W B) (d.act (origin W A)) := by
  induction d using MatrixIso.induction with
  | tight d h _ => exact .of_le (act_origin_tight_le d h)
  | diag _ h => exact thin_dial h
  | seq d e ih ik =>
    rw [act_seq]
    exact ik.trans (thin_act _ ih)

lemma same_origin (d : A ⇝ B) :
    Same (origin W B) (d.act (origin W A)) := by
  refine ⟨thin_origin d, ?_⟩
  simpa only [act_inv'] using thin_act d (thin_origin (invG d))

/-- Restrict the action of matrix isomorphisms to cells. -/
def enter (d : A ⇝ B) (x : Cell W A) : Cell W B where
  point := ⟨d.act x.val,
    (same_origin d).trans ⟨thin_act d x.same.1, thin_act d x.same.2⟩⟩
  small := (x.small.rescale _).push _ _ _

lemma enter_val (d : A ⇝ B) (x : Cell W A) : (d.enter x).val = d.act x.val := rfl

lemma vol_enter (d : A ⇝ B) (x : Cell W A) : vol (d.enter x) = vol x := by
  rw [← liftH_inj (H := RealGerm W.U), Cell.liftH_vol, enter_val, vol_act, Cell.liftH_vol]
