module

public import OAI.CategoryTheory.Langlands.ReductionTensor
public import OAI.CategoryTheory.Langlands.WinPP
public import OAI.NumberTheory.Langlands.GenericCylinder
public import OAI.NumberTheory.Langlands.RankHom

/-! Window and generic operations induced by a map with spectator. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wheel

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]

/-- Generic size, measured at a unit window. -/
def width (B : FB C) : ℝ := len C (win 1 B)

variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {W B V : FB C} {d e : ℝ}

def strip (d : ℝ) (W B : FB C) :
    RankHom (Sb (win d W)) (Sb (win d (W ⊗ₒ B))) where
  toFun X := X.tensor (⊤ : Sb (win d B))
  map_top' := (winTensorPP C d).cyl_top _
  map_bot' := (winTensorPP C d).cyl_bot _
  map_sup' := (winTensorPP C d).cyl_sup _
  map_inf' := (winTensorPP C d).cyl_inf _
  scale := width B
  scale_nonneg := (len C).nonneg _
  rk_apply' X := (sb_tensor_win B (fun e => evlen_scalar e _) (killed_win d W) X).trans
    (mul_comm ..)

lemma strip_apply (X : Sb (win d W)) :
    strip d W B X = X.tensor (⊤ : Sb (win d B)) := rfl

lemma strip_tau (s : ℝ) :
    strip d W B (tau s _).ker = (tau s _).ker := by
  rw [strip_apply,Sb.tensor_top,tensor_win_sub_ker B _ (killed_win d W)]
  exact congrArg Mor.ker (tau_tensor_right ..).symm

lemma strip_tau_push (s : ℝ) (X : Sb (win d W)) :
    strip d W B ((tau s _).push X) = (tau s _).push (strip d W B X) := by
  rw [strip_apply,strip_apply]
  change _ = (tau s (_ ⊗ₒ _)).push _
  rw [tau_tensor_right,Sb.push_tensor,Mor.aid_push]

lemma strip_down (h : d ≤ e) (X : Sb (win e W)) :
    strip d W B ((down W h).push X) = (down _ h).push (strip e W B X) := by
  rw [strip_apply,strip_apply]
  change _ = (down W h ⊗ₐ down B h).push _
  rw [Sb.push_tensor,Mor.push_top,(epic_down B h).range]

lemma strip_up (h : d ≤ e) (X : Sb (win d W)) :
    strip e W B ((up W h).push X) = (up _ h).push (strip d W B X) := by
  rw [← (epic_down W h).push_pull X,strip_down, ← Mor.seq_push, ← Mor.seq_push,
    down_up, down_up, strip_tau_push]

variable (f : Mor (W ⊗ₒ B) V)

/-- The wheel: tensor by a spectator, then take image. -/
def turn (d : ℝ) : SupBotHom (Sb (win d W)) (Sb (win d V)) where
  toFun X := ((win d).map f).push (strip d W B X)
  map_bot' := by simp
  map_sup' _ _ := by simp [Mor.push_sup]

lemma turn_apply (X : Sb (win d W)) :
    turn f d X = ((win d).map f).push (strip d W B X) := rfl

lemma turn_up (h : d ≤ e) (X : Sb (win d W)) :
    turn f e ((up W h).push X) = (up V h).push (turn f d X) := by
  rw [turn_apply,strip_up,← Mor.seq_push,up_nat,Mor.seq_push,turn_apply]

lemma turn_gap (X Y : Sb (win d W)) :
    gap (turn f d X) (turn f d Y) ≤ width B * gap X Y :=
  (Mor.gap_push ..).trans_eq ((strip d W B).gap_apply ..)

section
variable [GenericKit.{0}] [LengthComplete C]

lemma genRed_strip (d : ℝ) (X : Sb (gen C W)) :
    genRed (B := W ⊗ₒ B) d (X.tensor (⊤ : Sb (gen C B))) =
      strip d W B (genRed d X) := by
  rw [strip_apply,genRed_tensor,genRed_top]

def ray (X : Sb (gen C W)) : Sb (gen C V) :=
  ((gen C).map f).push (X.tensor (⊤ : Sb (gen C B)))

lemma turn_genRed (X : Sb (gen C W)) :
    turn f d (genRed d X) ≤ genRed d (ray f X) := by
  rw [turn_apply,← genRed_strip]
  exact push_genRed_le ..

lemma ray_small (X : Sb (gen C W)) :
    rk (ray f X) ≤ width B * rk X := by
  have h := congrArg rk (genRed_strip (B := B) 1 X)
  rw [rk_genRed,RankHom.rk_apply,rk_genRed,max_eq_left zero_le_one,one_mul,one_mul] at h
  exact (Length.sb_push_le ..).trans_eq h

lemma genRed_ray (j : IsoA (W ⊗ₒ B) V) (X : Sb (gen C W)) :
    genRed d (ray j.hom X) = turn j.hom d (genRed d X) := by
  rw [ray,genRed_push j.hom_isIso.strictMono,genRed_strip,turn_apply]

end

variable (j : IsoA (W ⊗ₒ B) V)

omit [Subsingleton (Eval C)] in
lemma mono : ((win d).map j.hom).Monic := ((win d).iso j).hom_monic
omit [Subsingleton (Eval C)] in
lemma epi : ((win d).map j.hom).Epic := ((win d).iso j).hom_epic

/-- In case of an isomorphism we have a rank hom. -/
def mirror (d : ℝ) : RankHom (Sb (win d W)) (Sb (win d V)) where
  toFun := turn j.hom d
  map_top' := by rw [turn_apply,map_top,Mor.push_top,(epi j).range]
  map_bot' := map_bot _
  map_sup' := map_sup _
  map_inf' X Y := by rw [turn_apply,map_inf,(mono j).push_inf]; rfl
  scale := width B
  scale_nonneg := (len C).nonneg _
  rk_apply' X := ((len C).sb_push_monic (mono j) _).trans ((strip d W B).rk_apply X)

lemma mirror_tau (s : ℝ) :
    mirror j d (tau s _).ker = (tau s _).ker := by
  change turn _ _ _ = _
  rw [turn_apply,strip_tau,← (mono j).ker_seq, tau_nat,Mor.ker_seq,(epi j).push_pull]

end OAI.NumberTheory.Langlands.LatticeModifications.Wheel
