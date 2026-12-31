module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Sampler.Draw
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.ScoreCall
import OAI.NumberTheory.Langlands.Score.D1Add
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Response stability under a single resampling
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
open _root_.MeasureTheory Set

open Surface

variable {K : Sky} {S : Static} {F : Surface K S}
variable {A B : Alphabet} {P : F.Plan A} {δ : ℝ}

namespace Sampler
variable (σ : Sampler P δ) (h : F.Sound) (w : σ.Sample)

open scoped Classical
variable (i : P.ι)

private def skip : (F.slot (σ.source w)).Cut A :=
  (σ.split h w).fuse fun j => if j = i then ⊥ else σ.cutAt w j

private theorem skip_proj (j) :
    (F.proj (σ.partition w) j).cut (skip σ h w i) =
    if j = i then ⊥ else σ.cutAt w j :=
  (σ.split h w).cut_fuse _ _

private theorem rank_gap :
    rk (σ.x h w) - rk (skip σ h w i) ≤ fraction P i := by
  rw [σ.rank, (σ.split h w).rk_eq (skip ..), ← Finset.sum_sub_distrib]
  simp_rw [skip_proj]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, rk_bot, mul_zero, sub_zero]
    exact mul_le_of_le_one_right (σ.lot.nonneg i) ((F.slot _).rk_le_one _)
  · intro j _ hn
    rw [ite_eq_right hn, sub_self]
  · simp

private theorem skip_le : skip σ h w i ≤ σ.x h w := by
  refine (σ.split h w).le_iff.mpr fun j => ?_
  rw [skip_proj, σ.proj]
  split
  · exact bot_le
  · exact le_rfl

variable {X : Shape K}

private def available (z : (F.slot X).Cut A) (j : P.ι) (a : σ.Ω j) : Prop :=
  ∀ e : (P.cell j a.1).Starts X, σ.cut j a.1 a.2 ≤ (F.crop e).cut z

private theorem into_le (e : (σ.source w).Starts X) (z : (F.slot X).Cut A) :
    F.into e (skip σ h w i) ≤ z ↔ ∀ j, j ≠ i → available σ z j (w j) := by
  rw [h.into_le, (σ.split h w).le_iff]
  simp_rw [skip_proj]
  have eq (j) : (F.crop (((σ.partition w).mask j).starts.trans e)).cut z =
      (F.proj (σ.partition w) j).cut ((F.crop e).cut z) := by
    rw [h.crop_trans]
    rfl
  constructor
  · intro f j n _
    specialize f j
    rw [ite_eq_right n] at f
    exact f.trans (eq j).ge
  · intro f j
    split
    · exact bot_le
    · rename_i n
      exact (f j n _).trans (eq j).le

include h in
private theorem common (v : σ.Sample) :
    ∃ X : Shape K, X.Active ∧ X.side = P.side ∧
      (σ.source w).Starts X ∧ (σ.source v).Starts X := by
  let Y (b : Bool) := if b then σ.source w else σ.source v
  let X := P.side.join Y
  have eq : X.thick = (σ.source w).thick + (σ.source v).thick := by
    simp [X,Y]
  have e : (σ.source w).Starts X := Filter.Eventually.of_forall fun z => by
    rw [eq, Profile.add_apply]
    exact le_add_of_nonneg_right ((σ.source v).thick.nonneg z)
  refine ⟨X, ⟨h.regular_join _ _ ?_, (σ.active h w).pos.trans_le (e.mass rfl)⟩, rfl, e,
    Filter.Eventually.of_forall fun z => ?_⟩
  · rintro (_|_)
    · exact (σ.active h v).reg
    · exact (σ.active h w).reg
  · rw [eq, Profile.add_apply]
    exact le_add_of_nonneg_left ((σ.source w).thick.nonneg z)

private theorem skip_resp (v : σ.Sample) (n : ∀ j, j ≠ i → w j = v j) :
    F.resp (skip σ h w i) = F.resp (skip σ h v i) := by
  obtain ⟨X, ax, s, e, f⟩ := common σ h w v
  have ee : F.into e (skip σ h w i) = F.into f (skip σ h v i) := by
    refine eq_of_forall_ge_iff fun z => ?_
    rw [into_le, into_le]
    exact forall_congr' fun j => forall_congr' fun ne => by rw [n j ne]
  have er := congrArg F.resp ee
  rw [h.resp_into (σ.active h w) ax e s.symm, h.resp_into (σ.active h v) ax f s.symm,
    σ.mass, σ.mass] at er
  have p := div_pos σ.valid.mass_pos ax.pos
  have eq := congrArg (fun q => q.toScore.scale (P.c / X.mass)⁻¹) er
  simp only [Score2.toScore_scale, Score.scale_scale _ p.le (inv_pos.mpr p).le,
    inv_mul_cancel₀ p.ne', Score.scale_one] at eq
  exact Score2.ext (congrArg Score.ge eq)

private theorem bridge {p q z : F.board.Flag A} {m : ℝ} (le₁ : z ≤ p) (le₂ : z ≤ q)
    (m₁ : p.mean - z.mean ≤ m) (m₂ : q.mean - z.mean ≤ m) :
    p.d1 q ≤ 2 * m := by
  have hp := p.l2.l1
  have hq := q.l2.l1
  have k := Score.mean_monotone z.l2.l1 (hp.inf hq) (le_inf le₁ le₂)
  rw [Score.d1_via_sup_mean hp hq]
  linarith [Score.mean_sup_add_inf hp hq]

theorem resample (v : σ.Sample) (n : ∀ j, j ≠ i → w j = v j) :
    (σ.y h w).d1 (σ.y h v) ≤ 2 * fraction P i := by
  have le (u) : F.resp (skip σ h u i) ≤ σ.y h u :=
    h.resp_mono (σ.active h u) (skip_le ..)
  have m (u) : (σ.y h u).mean - (F.resp (skip σ h u i)).mean ≤ fraction P i := by
    rw [σ.mean, h.mean_resp (σ.active h u)]
    exact rank_gap ..
  refine bridge (le w) ?_ (m w) ?_ <;> rw [skip_resp σ h w i v n]
  · exact le _
  · exact m _

end Sampler
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
