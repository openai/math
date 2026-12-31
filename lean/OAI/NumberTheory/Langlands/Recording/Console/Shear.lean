module

public import OAI.NumberTheory.Langlands.Recording.Console.Selector
import OAI.NumberTheory.Langlands.Length.SbDist

/-! Shear assembly. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {A : Room I C} [Abel C] [Measured C]

private theorem double_test {N} {S} {η : ℝ} (h : A.Test S η N) :
    ∃ R, A.DyTest R η (N+1) 0 ∧ (fun i j => bip.fst.push (R i j)) = S := by
  obtain ⟨B,g,⟨l,r⟩,rect,c⟩ := h
  have grow (X : C) : (N : ℝ) * len C X ≤ ((N+1 : ℕ) : ℝ) * len C X :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) ((len C).nonneg _)
  have fits (X : C) : len C X ≤ ((N+1 : ℕ) : ℝ) * len C X := by
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) ((len C).nonneg X)]
  have rect' : A.RectSum B g (N+1) := by
    obtain ⟨J,t,x,y,p,q⟩ := rect
    exact ⟨J,t,x,y,Nat.le_succ_of_le p,q⟩
  have rid : A.RectSum A A.id (N+1) := by
    refine ⟨Unit, inferInstance, fun _ _ => aid _,fun _ _ => aid _, by simp, ?_⟩
    funext i j
    simp [Room.id]

  refine ⟨fun i j => (bip.lift (aid _) (aid _)).push (S i j),
    ⟨A,B,g,A.id,A.id,⟨fun _ => fits _, fun _ => fits _⟩,
     ⟨fun i => (l i).trans (grow _),fun i => (r i).trans (grow _)⟩,
     dy_sum rect',rid,rid,fun i j => ((len C).sbDist_push ..).trans (c i j)⟩, ?_⟩
  funext i j
  rw [← Mor.seq_push,bip.lift_fst,Mor.aid_push]

theorem hasShear [HasMixer] : HasShear where
  rules h _ pos := Play.rules ⟨h,pos⟩
  correct := correct_proj
  inner L ε _ he := by
    obtain ⟨w,p,h⟩ := inner L he
    refine ⟨w,p,?_⟩
    intro I _ C _ _ _ _ _ _ m g A d s e
    obtain ⟨W,B,a,v,y,k,l⟩ := h ⟨g,s⟩ le_rfl e
    exact ⟨a.boost,y,v,k,l⟩
  projection L ε hL he := by
    obtain ⟨η,v,cheap⟩ := hushed (f := fun η => 10*L*√η) (half_pos he) (by fun_prop) (by simp)
    refine ⟨η, v, fun N => ?_⟩
    let := hasDy
    obtain ⟨w,p,h⟩ := HasDy.selector L (ε/2) hL (half_pos he) (N+1)
    refine ⟨w,p,?_⟩
    intro I _ C _ _ _ _ _ _ m g A S s test
    obtain ⟨R,t,r⟩ := double_test test
    obtain ⟨b,f,q,l,k,_,sel⟩ := h 0 p.le (by simp) g s v.le t
    refine ⟨b,f,l,k.trans (by linarith only [cheap]),?_⟩
    have e : (fun i j => bip.fst.push (b.relation R i j)) = b.sub S := by
      rw [← r]
      exact funext fun i => funext fun j => (plug b).first_sub R i j
    rw [← e]
    exact first_proj sel

end OAI.NumberTheory.Langlands.Recording.Console
