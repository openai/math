/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module

public import OAI.NumberTheory.EllipticRank.Down.Lane
public import OAI.NumberTheory.RankCircuits.Assembly.Dither

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Prism Assembly ScaleSeq

def dummy : Strip := ⟨0,1/20,1,1,2000,1,
  by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,Or.inl rfl⟩

variable (d : Recipe)

open scoped Classical

def sign (x : lane) : ℝ := if d.rank then 1 else if isnd x = std true then -1 else 1

def jit (x : lane) : ℝ := sts (jitterU x)

lemma sign_val (x) : sign d x = 1 ∨ sign d x = -1 := by unfold sign; split_ifs <;> simp

lemma jit_st (x) : HasSt (jitterU x) (jit x) := has_sts (by trop only [u_abs x])
lemma jit_abs (x) : |jit x| ≤ 1 := ((jit_st x).abs.le .one).mpr (.of_le (u_abs x))

lemma dummy_color (x) : color d dummy x = std (sign d x) := by
  rw [color_eq,sign,show dummy.σ = 1 by rfl,std_one,one_mul]
  split_ifs <;> standardize <;> norm_num

lemma signed (q : Strip) (hr : d.rank = true → q.σ = 1) (x : lane) :
    color d q x = std (q.σ * sign d x) := by
  rw [color_eq,sign,std_mul]
  split
  · rw [hr (by assumption),std_one,one_mul]
  · split <;> standardize <;> norm_num



variable (G : Scale)

def sway : Dither G lane where
  P := HDist.unif lane
  sign x := G.res (color d dummy x)
  u x := G.res (jitterU x)
  signs x := by rtrop only [color_sign d dummy x]
  bounds x := by rtrop only [u_abs x]
  sign_legal := G.legal_res_of_mod (by legal) (fun x => by trop only [color_sign d dummy x])
  u_legal := G.legal_res_of_mod (by legal) (fun x => by trop only [u_abs x])
  mean := by
    have eq x : G.res (color d dummy x) * G.res (jitterU x)
        = G.res (jitterU x * color d dummy x) := by
      rw [mul_comm]; symm
      exact Scale.res_mul (by trop only [u_abs x]) (by trop only [color_sign d dummy x])
    simp_rw [eq]
    rw [rexpect,reval_res (g:=fun x => jitterU x * color d dummy x) _ (by legal)
      (fun x => by trop only [u_abs x,color_sign d dummy x])]
    change G.res (hexpect _ _) ≺ _
    rw [u_color_zero,Scale.res_zero]
    trop
  variance := by
    have eq x : (G.res (jitterU x))^2 = G.res ((jitterU x)^2) :=
      (Scale.res_pow (by trop only [u_abs x]) _).symm
    simp_rw [eq]
    have m x : G.Mod ((jitterU x)^2) := by trop only [u_abs x]
    rw [rexpect,reval_sub (g:=fun _ => 1 / 3) _ (G.legal_res_of_mod (by legal) m) (by legal),
      reval_res _ (by legal) m]
    change G.res (hexpect _ _) - rexpect _ (fun _ => (1: G.R) / 3) ≺ _
    rw [u_mean_sq,rexpect_const (HDist.unif lane) (1/3 : G.R)]
    rtrop +ring


lemma sway_sign (x) : HasSt ((sway d G).sign x) (sign d x) := by
  change HasSt (G.res (color d dummy x)) _
  rw [dummy_color, Scale.res_std]
  exact .ofReal _ _

lemma sway_jit (x) : HasSt ((sway d G).u x) (jit x) := by
  change HasSt (G.res (jitterU x)) _
  rtrop only [jit_st x]

end OAI.NumberTheory.RankCircuits.Collision
