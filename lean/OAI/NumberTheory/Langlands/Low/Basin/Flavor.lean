module

public import OAI.NumberTheory.Langlands.Low.Hide
import OAI.NumberTheory.Langlands.Length.H
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Profile transfer for closed cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open scoped Ac

namespace Basin

open CategoryTheory.Langlands

section
variable {D : Ac.{0}} [Abel D] [Measured D] [TauDepth D] {X Y : D}

private theorem h_obj (p : Sb X) (t : ℝ) :
    (len D).h p.obj t = (len D).sb p - (len D).sb ((tau t X).push p) := by
  rw [← Length.rk_incl_seq, ← tau_nat, Length.rk_seq_monic _ _ p.incl_monic,
    Length.rk, tau_range, Length.sb_D]
  exact (sub_sub_cancel _ _).symm

private theorem h_quot (p : Sb X) (t : ℝ) :
    (len D).h p.quot t = (len D).sb ((tau t X).pull p) - (len D).sb p := by
  have H : (tau t X).pull p = p.proj.pull (Depths.K t p.quot) := by
    rw [← tau_ker, ← Mor.ker_seq, ← tau_nat, Mor.ker_seq, Sb.ker_proj]
  let := (len D).balanced_of_tau
  rw [H, Length.sb_pull, p.proj_epic.range, inf_top_eq, Sb.ker_proj, Length.sb_K,
    add_sub_cancel_right]

theorem profile_image (f : Mor X Y) (p : Sb Y) :
    (len D).profile (f ≫ₐ p.proj).range.obj = (len D).profile (f.pull p).quot := by
  have h := funext ((len D).h_iso (f ≫ₐ p.proj).quotKerIsoRange.symm)
  rw [Mor.ker_seq, Sb.ker_proj] at h
  unfold Length.profile
  rw [h]

end

variable {N C : Ac.{0}} [Tensor N]
  [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
variable {S : Store.{0}} {B : ChartBook S}
variable {F : TFun N (FB C)} {K : PackOn B N}
variable {X Y : N} {d c : ℝ}

variable (M : Basin F K) (hd : 0 < d) (i : B.Chart)
local notation "R" X:max => F (K.bat i ⊗ₒ X)

theorem closeArr_push (g : Mor (win d (R X)) (win d (R Y))) (p : Sb (win d (R X))) :
    (M.closeArr hd i g).push (M.close hd i p) = M.close hd i (g.push p) :=
  ((M.hide hd i).push g p).symm

theorem profile_close_obj (p : Sb (win d (R X))) :
    (len M.D).profile (M.close hd i p).obj = (len C).profile p.obj := by
  suffices (len M.D).h (M.close hd i p).obj = (len C).h p.obj by
    unfold Length.profile
    rw [this]
  funext t
  rw [h_obj, h_obj, ← M.closeArr_tau hd i, closeArr_push, M.len_close, M.len_close]

theorem closeArr_pull (g : Mor (win d (R X)) (win d (R Y))) (p : Sb (win d (R Y))) :
    (M.closeArr hd i g).pull (M.close hd i p) = M.close hd i (g.pull p) :=
  ((M.hide hd i).pull g p).symm

theorem profile_close_quot (p : Sb (win d (R X))) :
    (len M.D).profile (M.close hd i p).quot = (len C).profile p.quot := by
  suffices (len M.D).h (M.close hd i p).quot = (len C).h p.quot by
    unfold Length.profile
    rw [this]
  funext t
  rw [h_quot, h_quot, ← M.closeArr_tau hd i, closeArr_pull, M.len_close, M.len_close]

theorem closeArr_range (g : Mor (win d (R X)) (win d (R Y))) :
    (M.closeArr hd i g).range = M.close hd i g.range := by
  rw [← Mor.push_top, ← Mor.push_top, ← closeArr_push]
  rw [show M.close hd i (⊤ : Sb (win d (R X))) = ⊤ from (M.hide hd i).app_top]

end Basin
end OAI.NumberTheory.Langlands.Low
