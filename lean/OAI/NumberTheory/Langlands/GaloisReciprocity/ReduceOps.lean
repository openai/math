module

public import OAI.NumberTheory.Langlands.FlagOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LensLaw
import OAI.NumberTheory.Langlands.GaloisReciprocity.Transmission
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# Preservation through reduction

Single reduction preserves rank exactly, including after one more
specialization via a lens. Hence it preserves laws, and contracts
both flag distances. On sums in independent factors reduction is exact.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {K : Sky} {S : Static} {A B C : Alphabet}

namespace Beam

variable {X Y : Screen S}

def Fidelity (b : Beam X Y) : Prop :=
  ∀ ⦃A⦄ (x : X.Cut A), rk (b.cut x) = Y.rank * rk x

namespace Fidelity
variable {b : Beam X Y} (h : b.Fidelity)
include h

theorem law (x : X.Flag A) :
    (b.flag x).law = Y.rank.toNNReal • x.law := by
  apply Score.law_unique
  refine ⟨inferInstance, fun t => ?_⟩
  rw [ge_flag, h, ← x.toScore.law_real_Ici]
  simp [Measure.real, Real.coe_toNNReal _ Y.rank_nonneg]

theorem law_eq (hy : Y.rank = 1) (x : X.Flag A) : (b.flag x).law = x.law := by
  rw [h.law, hy, Real.toNNReal_one, one_smul]

theorem mean (x : X.Flag A) :
    (b.flag x).mean = Y.rank * x.mean := by
  unfold Score.mean
  rw [h.law, integral_smul_nnreal_measure]
  change (Y.rank.toNNReal : ℝ) * _ = _
  rw [Real.coe_toNNReal _ Y.rank_nonneg]

private theorem thinOne : Thin (fun _ : Unit => b) (fun _ => 1) 1 := by
  apply Thin.single zero_le_one
  intro A x y e
  rw [h, h, ← mul_sub]
  exact mul_le_mul_of_nonneg_right Y.rank_le_one (sub_nonneg.mpr (rk_mono e))

theorem d1_le (x y : X.Flag A) : (b.flag x).d1 (b.flag y) ≤ x.d1 y := by
  simpa using h.thinOne.d1_le x y

theorem dist_le (x y : X.Flag A) : dist (b.flag x) (b.flag y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  simpa using h.thinOne.dist_sq_le x y

theorem mod : b.Mod := by
  intro A x y
  simp only [lip_apply, h _, ← mul_add]
  rw [rk_sup_add_rk_inf]

end Fidelity
end Beam

namespace Surface.SlotLaw

variable {F : Surface K S} (hf : F.SlotLaw) {d : Shot} {X Y : Shape K}
include hf

theorem reduction (X : Shape K) : (F.reduce X).Fidelity :=
  fun _ => hf.rk_reduce X

theorem lensReduction (hl : F.LensLaw) (h : d.On X Y) :
    ((F.left d X Y).comp (F.reduce X)).Fidelity := by
  intro A x
  rcases (F.lens d X Y).screen.rank_spec with e | e
  · rw [(F.lens d X Y).screen.trivial_cut e (((F.left d X Y).comp (F.reduce X)).cut x),
      Rack.rk_top, e, zero_mul]
  apply mul_left_cancel₀ ((hl.lens_rank h).mp e).ne'
  rw [Beam.cut_comp, hl.area_left h, e, one_mul, Shot.area]
  rw [mul_comm]
  refine Eq.trans ?_ (d.contact_smul_left K X.thick Y.thick ⟨rk x, rk_nonneg x⟩)
  exact d.contact_congr (hf.occ_reduce X x) (Filter.EventuallyEq.refl ..)

variable {f : Port A C} {g : Port B C} (ha : f.Apart g)
include ha

theorem reduce_inf_apart (X : Shape K) (x : F.board.Cut A) (y : F.board.Cut B) :
    (F.reduce X).cut (F.board.push f x ⊓ F.board.push g y) =
      (F.reduce X).cut (F.board.push f x) ⊓ (F.reduce X).cut (F.board.push g y) := by
  apply hf.eq_of_len (le_inf ((F.reduce X).monotone inf_le_left)
    ((F.reduce X).monotone inf_le_right))
  rw [hf.len_eq, hf.len_eq, Beam.cut_push, Beam.cut_push]
  apply le_of_eq
  apply Side.mass_congr
  filter_upwards [hf.occ_indep_reduce ha ((F.reduce X).cut x) y,
    hf.occ_reduce X x, hf.occ_reduce X (F.board.push f x ⊓ F.board.push g y)] with z h h₁ h₂
  rw [h, h₁, h₂, hf.board_indep ha]
  ring

theorem reduce_sup_apart (X : Shape K) (x : F.board.Cut A) (y : F.board.Cut B) :
    (F.reduce X).cut (F.board.push f x ⊔ F.board.push g y) =
      (F.reduce X).cut (F.board.push f x) ⊔ (F.reduce X).cut (F.board.push g y) := by
  symm
  apply eq_of_le_of_rk_ge (sup_le ((F.reduce X).monotone le_sup_left)
    ((F.reduce X).monotone le_sup_right))
  have t := hf.mod_reduce X C (F.board.push f x) (F.board.push g y)
  simp only [Beam.lip_apply] at t
  rw [hf.reduce_inf_apart ha] at t
  exact (add_right_cancel (t.trans (rk_sup_add_rk_inf ..).symm)).le

theorem reduce_add_apart (X : Shape K) (x : F.board.Flag A) (y : F.board.Flag B) :
    (F.reduce X).flag (F.board.run f x + F.board.run g y) =
      (F.slot X).run f ((F.reduce X).flag x) + (F.slot X).run g ((F.reduce X).flag y) := by
  rw [Beam.flag_add, Beam.flag_run, Beam.flag_run]
  · exact fun _ _ => hf.reduce_inf_apart ha X _ _
  · exact fun _ _ => hf.reduce_sup_apart ha X _ _

end Surface.SlotLaw
end OAI.NumberTheory.Langlands.GaloisReciprocity
