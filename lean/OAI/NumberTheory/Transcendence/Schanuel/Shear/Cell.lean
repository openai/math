module

public import OAI.NumberTheory.Transcendence.Schanuel.Shear.Switch
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellAction
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellGenerator
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Fiber

/-!
# Bounding a tagged cell

One generator handles both branches of the tagged matrix.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Shear
open Tensor Presentation ShiftedLattice Circuit Matrix Filter
open scoped Classical

section Pin
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

lemma pin (t : ℝ) (net : Layout ℝ X) (y : ℝ) (B A : Matrix X X ℂ)
    (hA : A = 1 ∨ A = B) :
    ∃ E, Cost t (Gen.pulse net).pp.portLayout (packet net y B).pp.portLayout E 0 ∧
      (Gen.pulse net).pp.Action (packet net y B).pp A E := by
  have H : ∃ b : Bool, (packet net y B).mat.submatrix id (fun x => (x,b)) = A := by
    rcases hA with rfl|rfl
    · exact ⟨false, by ext; simp [packet,switch,Matrix.one_apply]⟩
    · exact ⟨true, by ext; simp [packet,switch]⟩
  obtain ⟨b,hb⟩ := H
  refine ⟨(probe (fun x => (x,b)))ᵀ, ?_, ?_⟩
  · apply Cost.transpose
    exact Cost.probe t (fun _ _ h => congrArg Prod.fst h)
      (fun _ _ _ e => ⟨e,fun _ => rfl⟩)
  · intro v x h
    rw [PP.sol_pp] at h ⊢
    rw [mulVec_mulVec, mul_probe, ← h]
    exact (congrArg (fun M : Matrix X X ℂ => M *ᵥ v) hb).trans
      (congrArg (fun w => A *ᵥ w) (Matrix.one_mulVec (v : X → ℂ)).symm)

lemma packet_rad (net : Layout ℝ X) (y : ℝ) (B : Matrix X X ℂ) :
    (packet net y B).portLayout.rad ≤ max (Gen.pulse net).portLayout.rad |y| :=
  le_trans (PortLayout.rad_prod_le (Gen.pulse net).portLayout (PortLayout.atom y Bool))
    (max_le_max le_rfl (PortLayout.rad_atom_le ..))

end Pin

variable {ι : Type} {W : Env ι} [Sound]

lemma vol_song {R : Reg ι} (g : ∀ i, Gen (R i)) (hr) :
    vol (Rep.song W R g hr).lat = trim W.U (fun i => (g i).vol (W.bell i)) := by
  rw [vol_floor_lat]
  congr 1
  funext i
  change (g i).pp.vol _ = _
  rw [PP.vol, Totals.pp, Gen.total, mul_div_cancel_left₀]
  positivity

variable {R : ThermalReg W.thermalScale} {net : ∀ i, Layout ℝ (R i)}
variable {x : Cell W R}

private lemma lat_packet
    (hx : x.Play (fun i => Gen.pulse (net i)))
    (y : ι → ℝ) (B A : Mats R.toFrame R.toFrame)
    (hA : ∀ i, A i = 1 ∨ A i = B i) (hr) :
    x.val.Arrow (Rep.song W R (fun i => packet (net i) (y i) (B i)) hr).lat A := by
  rw [← hx.lat]
  exact Rep.Lit.lat_arrow ⟨fun _ => 0, by simpa using W.mild_const 0,
    Eventually.of_forall (fun i => pin _ _ _ _ _ (hA i))⟩

lemma packet_call [HasCellAction]
    (hx : x.Play (fun i => Gen.pulse (net i)))
    {y : ι → ℝ} (hy : W.Mild (fun i => |y i| / W.eps i))
    (g : R ⇝ R) (s : ℝ) {a : ℝ}
    (h : ∀ᶠ i in W.U,
      (packet (net i) (y i) ((Real.exp (-s / W.t i) : ℂ) • g.mat i)).vol (W.bell i) -
        (Gen.pulse (net i)).vol (W.bell i) ≤ a) :
    call x (run g x) s ≤ a := by
  let B : Mats R.toFrame R.toFrame := fun i =>
    (Real.exp (-s / W.t i) : ℂ) • g.mat i
  let G := fun i => packet (net i) (y i) (B i)
  have hr : W.Mild (fun i => (G i).portLayout.rad / W.eps i) :=
    (hx.mild.max hy).of_le fun i => by
      rw [max_div_div_right (W.eps_pos i).le]
      exact div_le_div_of_nonneg_right (packet_rad ..) (W.eps_pos i).le

  let z := (Rep.song W R G hr).lat
  have hd : x.val ≤ z := (Lat.arrow_one_iff _ _).mp
    (lat_packet hx y B 1 (fun _ => Or.inl rfl) hr)
  have hf : shift (run g x).val (-s) ≤ z := by
    rw [Cell.run_val, MatrixIso.act, Lat.rescale_self, Lat.shift_eq, Lat.push_push, Lat.push_le]
    refine lat_packet hx y B _ (fun i => Or.inr ?_) hr
    rw [dilation, Matrix.smul_mul, Matrix.one_mul]
  have u : call x.val (run g x).val s ≤ algebraMap ℝ _ a := by
    rw [call_eq_gap]
    apply (gap_mono_left hf _).trans
    rw [gap_eq_sub hd, ← hx.lat]
    dsimp only [z]
    rw [vol_song, vol_song, ← trim_sub, ← trim_const]
    exact trim_mono h
  rw [← Cell.liftH_call] at u
  exact (liftH_le (H := RealGerm W.U)).mp u

open MeasureTheory

private lemma tail_bound {u v : Cell W R} {h : ℝ} (hh : 0 < h)
    (hb : ∀ s, 0 ≤ s → call u v s ≤ 15 * (h * Real.exp (-s / (8*h)))) :
    tail u v 0 ^ 2 ≤ 240 * h^2 := by
  have ha : -1 / (8*h) < 0 := by rw [neg_div]; simp; positivity
  calc
    _ ≤ 2 * ∫ s in Set.Ioi 0, 15*h * Real.exp ((-1 / (8*h)) * s) := by
      rw [tail_sq]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply setIntegral_mono_on (integrable_call_Ioi ..)
        ((integrableOn_exp_mul_Ioi ha 0).integrable.const_mul _)
        measurableSet_Ioi
      intro s hs
      rw [div_mul_eq_mul_div, neg_one_mul, mul_assoc]
      exact hb s (le_of_lt hs)
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi ha, mul_zero, Real.exp_zero,
        div_div_eq_mul_div]
      ring

lemma dist_bound [HasCellAction] (x : Cell W R) (g : R ⇝ R) {h : ℝ} (hh : 0 < h)
    (h₁ : ∀ s, 0 ≤ s → call x (run g x) s ≤ 15 * (h * Real.exp (-s / (8*h))))
    (h₂ : ∀ s, 0 ≤ s → call x (run (invG g) x) s ≤ 15 * (h * Real.exp (-s / (8*h)))) :
    dist (run g x) x ≤ 128 * h := by
  have e : call (run g x) x = call x (run (invG g) x) := by
    rw [← LatticeAction.call_run (invG g) (run g x) x, run_inv g x]
  rw [← e] at h₂
  nlinarith [tail_bound hh h₁, tail_bound hh h₂, dist_sq_tail (run g x) x]

end OAI.NumberTheory.Transcendence.Schanuel.Shear
