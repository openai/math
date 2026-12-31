module

public import OAI.NumberTheory.Langlands.Matinee
import OAI.NumberTheory.Langlands.GaloisReciprocity.Negative
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.WinWeaveRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.WeaveRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.HeightExcess
import OAI.NumberTheory.Langlands.Sb.SbTensorLength

/-!
# Proof of Matinee

First, specialization exact on clear cuts of any neutral bundle
by excess bound, hence on static cylinders even after tensoring.
Use that and the port independence results to manufacture both
screens and the specialization beam.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.MatineeAPI

open CategoryTheory.Langlands

open ArithmeticIntersections OrderDual Arith

variable {R : Arith}
variable {S : Static} {M : MountOp S R} (h : M.Valid)
variable {v : R.Place} (s : Specialization v) [s.Good] (a b : ℝ)

private theorem exact_clear {A : R.Bundle} (hA : A.Neutral) {x y : A.Cut}
    (hx : A.Clear x) (hy : A.Clear y) :
    s.sp a b A (x ⊓ y) = s.sp a b A x ⊓ s.sp a b A y ∧
    s.sp a b A (x ⊔ y) = s.sp a b A x ⊔ s.sp a b A y := by
  have e := hA.height_pays (v := fun _ : Unit => v) (fun _ _ h => (h rfl).elim)
    (fun _ => s) {()} (fun _ => a) (fun _ => b) x y
  rw [hA.height_eq_zero_iff.mpr hx, hA.height_eq_zero_iff.mpr hy, add_zero,
    Finset.sum_singleton] at e
  have g := ENNReal.ofReal_eq_zero.mp (le_bot_iff.mp ((le_add_self ..).trans e))
  constructor
  · apply eq_of_le_of_rk_ge
    · exact le_inf (s.sp_mono _ _ _ inf_le_left) (s.sp_mono _ _ _ inf_le_right)
    rw [Specialization.excess, mul_sub, Place.len, mul_div_cancel₀ _ v.weight_pos.ne',
      ← mul_assoc, ← s.deg_sp, sub_nonpos] at g
    exact g
  · symm
    apply eq_of_le_of_rk_ge
    · exact sup_le (s.sp_mono _ _ _ le_sup_left) (s.sp_mono _ _ _ le_sup_right)
    rw [s.excess_eq, mul_sub, Place.len, mul_div_cancel₀ _ v.weight_pos.ne',
      ← mul_assoc, ← s.deg_sp, sub_nonpos] at g
    exact g

variable (X : R.Bundle) {A : Alphabet}

private theorem tank (M : MountOp S R) (A : Alphabet) :
    rk (⊤ : (X.tensor (M.r.tile A)).Cut) = X.rank := by
  calc
    _ = (X.tensor (M.r.tile A)).rank := Sb.rk_top _
    _ = X.rank * (M.r.tile A).rank := R.rank_tensor ..
    _ = _ := by rw [M.r.rank_tile, mul_one]

include h

private theorem finite_trait (d : S.Cut A) :
    (M.r.tile A).Rational (M.trait d) :=
  Bundle.height_finite.mp (by
    rw [(M.r.neutral A).height_eq_zero_iff.mpr (h.clear d)]
    exact ENNReal.zero_ne_top)

private theorem rk_trait (d : S.Cut A) :
    rk (Sb.tensor (⊤ : X.Cut) (M.trait d)) = X.rank * (1 - rk d) := by
  rw [← h.rk_trait, show X.rank = rk (⊤ : X.Cut) from (Sb.rk_top X.gen).symm]
  exact Sb.len_sb_tensor ..

variable [Ambient R]

@[instance_reducible] private def gen : Negative S where
  size := X.rank
  Cut A := (X.tensor (M.r.tile A)).Cut
  rk_top A := tank X M A
  push := M.r.weave X
  push_refl := M.r.weave_refl X
  push_trans := M.r.weave_trans X
  rk_push := M.r.rk_weave X
  push_top := M.r.weave_top X
  push_bot := M.r.weave_bot X
  push_inf := M.r.weave_inf X
  push_sup := M.r.weave_sup X
  st d := .tensor ⊤ (M.trait d)
  rk_st d := rk_trait h X d
  st_top {_} := by rw [h.top, Sb.tensor_bot]
  st_bot {_} := by rw [h.bot, Sb.top_tensor_top]
  st_inf c d := by rw [h.inf, Sb.tensor_sup]
  st_sup c d := by simp only [h.sup, Sb.top_tensor, (tLeft_exact _).sub_inf]
  st_push f d := by
    rw [h.push]
    exact (M.r.weave_tensor X f ⊤ (M.trait d)).symm
  indep {_ _ _ _ g} k x d := by
    rw (transparency := .instances) [M.r.weave_tensor X g, M.r.rk_weave_indep _ k, h.rk_trait]

@[instance_reducible] private def win : Negative S where
  size := width a b * X.rank * v.weight
  Cut A := Sb (v.reduce a b (X.tensor (M.r.tile A)).obj)
  rk_top A := by
    rw [← s.sp_top a b (X.tensor (M.r.tile A)), s.rk_sp, tank]
    ring
  push := M.r.weaveWin X v a b
  push_refl := M.r.weaveWin_refl X v a b
  push_trans := M.r.weaveWin_trans X v a b
  rk_push := M.r.rk_weaveWin X v a b
  push_top := M.r.weaveWin_top X v a b
  push_bot := M.r.weaveWin_bot X v a b
  push_inf := M.r.weaveWin_inf X v a b
  push_sup := M.r.weaveWin_sup X v a b
  st {A} d := s.sp a b (X.tensor (M.r.tile A)) (.tensor ⊤ (M.trait d))
  rk_st d := by
    rw (transparency := .instances) [s.rk_sp, rk_trait h X]
    ring
  st_top {_} := by rw [h.top, Sb.tensor_bot, s.sp_bot]
  st_bot {_} := by rw [h.bot, Sb.top_tensor_top, s.sp_top]
  st_inf {A} c d := by
    rw [s.sp_rgt, s.sp_rgt, s.sp_rgt, h.inf,
      (exact_clear s a b (M.r.neutral A) (h.clear c) (h.clear d)).2, v.rgt_sup]
  st_sup {A} c d := by
    rw [s.sp_rgt, s.sp_rgt, s.sp_rgt, h.sup,
      (exact_clear s a b (M.r.neutral A) (h.clear c) (h.clear d)).1, v.rgt_inf]
  st_push f d := by
    rw (transparency := .instances) [h.push, ← M.r.weave_tensor X, M.r.sp_weave]
  indep k x d := by
    rw [M.r.rk_weaveWin_indep _ _ _ _ k x (finite_trait h d), h.rk_trait]

@[instance_reducible] private def mkLobby : M.Lobby X where
  gen := (gen h X).screen
  raw := (gen h X).raw
  rank_gen := (gen h X).scale_size
  rk_raw := (gen h X).rk_raw
  raw_push _ _ := rfl
  raw_st x := congrArg toDual (Sb.top_tensor X.gen (M.trait x))

private def mkMatinee : M.Matinee X s a b where
  toLobby := mkLobby h X
  win := (win h s a b X).screen
  winRaw := (win h s a b X).raw
  rank_win := (win h s a b X).scale_size.trans (by
    change 0 < width a b * X.rank * v.weight ↔ _
    rw [mul_pos_iff_of_pos_right v.weight_pos, mul_pos_iff]
    simp [width])
  rk_winRaw := (win h s a b X).rk_raw
  winRaw_push _ _ := rfl
  beam := (gen h X).beam (win h s a b X) (v.weight * width a b)
    (mul_nonneg v.weight_pos.le (le_max_right _ _))
    (by change width a b * X.rank * v.weight = _ * X.rank; ring)
    (fun {A} => s.sp a b (X.tensor (M.r.tile A)))
    (fun e => s.sp_mono a b _ e) (M.r.sp_weave X a b s) (fun _ => rfl) (s.rk_sp a b _)
  winRaw_beam _ := rfl

omit h

public theorem assembled : MatineeAPI where
  lobby h X := ⟨mkLobby h X⟩
  matinee h X _ _ _hs a b := ⟨mkMatinee h _ a b X⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.MatineeAPI
