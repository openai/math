module

public import OAI.NumberTheory.ShaFiniteness.FS.Full
public import OAI.NumberTheory.ShaFiniteness.Jets.MatrixKit
public import OAI.NumberTheory.ShaFiniteness.Activation.EyeMore
import OAI.NumberTheory.ShaFiniteness.Arch.Aut

/-!
# Invertibility and prices of matrix actions on slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Stage Obj OAI.NumberTheory.RankCircuits Jets Function
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script}

lemma BAction.act_bijective {C : Stage} [C.Full] {V : C.Obj} (P : BAction D V)
    {T : D.Bop} (r : T.Rat) (h : ∀ σ, Bijective (P.vert (T σ))) :
    Bijective (P.act T) := by
  have hi : Injective (P.act T) := by
    intro x y he
    have hp (σ) : P.pr {σ} x = P.pr {σ} y := by
      apply (h σ).1
      simpa only [← Hom.mul_apply, P.pr_mul_act σ r] using congrArg (P.pr {σ}) he
    calc
      x = (1 : V ⟶ₒ V) x := rfl
      _ = (1 : V ⟶ₒ V) y := by simp only [← P.sum_pr, Hom.sum_apply, hp]
      _ = y := rfl
  exact ⟨hi,Hom.surjective_of_injective hi rfl⟩

variable {W : WC D.wt} [W.Sound] {s : Stamp}

namespace Plate.Full
variable {P : Plate D W s} (p : P.Full)
include p

variable {T : D.Bop}

lemma eligible_bijective {safe : Subgroup Gate} (h : ∀ σ, Eligible D.n safe (T σ)) :
    Bijective (P.act T) :=
  P.act_bijective (fun σ => (h σ).rat) (fun σ => (h σ).bijective p.specRank)


lemma pure_bijective (r : T.Rat) (k : T.Pure) (hu : ∀ σ, IsUnit (T σ)) :
    Bijective (P.act T) :=
  P.act_bijective r (fun σ => p.specRank.bijective (r σ) (k σ) (hu σ))

lemma branch_low (r : T.Rat) (σ) {ε} (h : Low D.n ε (T σ)) :
    len (P.branch σ (P.act T).range) ≤ len (P.branch σ ⊤) * ε := by
  obtain ⟨L,F,R,a,b,c,d,t,h⟩ := h
  have k : len ((P.vert F).map (P.branch σ ⊤)) = len (P.branch σ ⊤) * F.rank := by
    rw [← p.rank_single σ b d, ← Hom.map_top, P.branch_single σ b, P.branch_vert σ b]
  rw [← Hom.map_top, P.branch_act σ r, h, P.vert_mul (a.mul b) c, P.vert_mul a b,
    Hom.mul_map, Hom.mul_map, ← P.branch_vert σ c]
  refine ((P.vert L).len_map_le _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (Cut.len_nonneg _))
  rw [← k]
  exact len_mono ((P.vert F).map_mono (P.branch_mono σ le_top))

lemma low (r : T.Rat) {ε : D.Br → ℝ} (h : ∀ σ, Low D.n (ε σ) (T σ) ∨ ε σ = 1) :
    len (P.act T).range ≤ ∑ σ, len (P.branch σ ⊤) * ε σ := by
  rw [← Hom.map_top, (P.split_top.map r).len]
  refine Finset.sum_le_sum fun σ _ => ?_
  rcases h σ with h|h
  · exact p.branch_low r σ h
  · rw [h,mul_one]
    exact len_mono (P.branch_mono σ le_top)

lemma low_uniform (r : T.Rat) {ε} (h : ∀ σ, Low D.n ε (T σ)) :
    len (P.act T).range ≤ P.obj.vol * ε := by
  convert p.low r (ε := fun _ => ε) (fun σ => .inl (h σ)) using 1
  rw [← Obj.len_top, P.split_top.len, Finset.sum_mul]

lemma clears (r : T.Rat) {c} (hc : 0 ≤ c) (h : ∀ σ, Clears D.n c (T σ)) (w) :
    (P.sep w).Fee (P.sep w) (P.act T) (2*c*P.capacity) := by
  choose x hx good cheap good' cheap' using h
  let M : D.Bop := fun σ => Op.scalar (x σ)
  have gm : M.Good := good
  have m : M.Pure := fun _ => Op.pure_scalar _
  have mb := p.pure_bijective gm.rat m (by
    intro σ
    exact ⟨⟨Op.scalar (x σ),Op.scalar ((x σ)⁻¹),
      by rw [← Op.scalar_mul, mul_inv_cancel₀ (hx σ), Op.scalar_one],
      by rw [← Op.scalar_mul, inv_mul_cancel₀ (hx σ), Op.scalar_one]⟩,
      rfl⟩)
  have mt : (M*T).Good := good'
  have hm := p.fee_sep gm cheap w w
  have hmt := p.fee_sep mt cheap' w w
  let i : P.obj ≅ₒ P.obj := ⟨P.act M, mb⟩
  have he : i.symm.hom.comp (P.act (M*T)) = P.act T := by
    rw [P.act_mul gm.rat r]
    ext y
    exact i.symm_apply_apply (P.act T y)
  have hh := (hm.inverse (g := i.symm.hom) i.symm_apply_apply i.apply_symm_apply).comp hmt
  rwa [he, sub_self, add_zero, add_sub_cancel_left, max_eq_left hc, ← add_mul, ← two_mul] at hh

end Plate.Full

namespace Board.Eye
variable {P : Board D W s} (e : P.Eye)

/-- Valid operator acting invertibly on the bar. -/
structure Turn (T : D.Bop) : Prop where
  valid : e.Valid T
  bijective : Bijective (e.see T)

lemma turn {T : D.Bop} (r : T.Rat) (k : T.Safe e.safe)
    (inv : ∀ σ, (Ring.inverse (T σ)).Supported e.safe)
    (u : ∀ σ, IsUnit (T σ))
    (g : ∀ σ, At (D.emb e.v.2 σ) (T σ)) :
    e.Turn T :=
  let v : e.Valid T := ⟨r,fun σ => (g σ).1.integral,k⟩
  ⟨v, e.see_bijective v (fun σ => (g σ).2) inv
    (funext (fun σ => Ring.inverse_mul_cancel _ (u σ)))⟩

lemma eligible_turn {T : D.Bop}
    (h : ∀ σ, Eligible D.n e.safe (T σ))
    (g : ∀ σ, At (D.emb e.v.2 σ) (T σ)) :
    e.Turn T :=
  e.turn (fun σ => (h σ).rat) (fun σ => (h σ).supp)
    (fun σ => (h σ).inv_supp) (fun σ => (h σ).unit) g

end Board.Eye

end OAI.NumberTheory.ShaFiniteness
