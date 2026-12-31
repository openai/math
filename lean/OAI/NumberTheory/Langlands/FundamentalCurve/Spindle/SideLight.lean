module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.RayRoute
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive

/-!
# Angles and left lighting
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]


open Matrix

private lemma psd_block {K : Type} [Fintype K] {A : M.Sq (J ⊕ K)}
    (h : M.PSD A) (z : A.toBlocks₂₂ = 0) :
    A = fromBlocks A.toBlocks₁₁ 0 0 0 := by
  obtain ⟨F,rfl⟩ := h.gram'
  let l := F.submatrix id Sum.inl
  let r := F.submatrix id Sum.inr
  change rᴴ * r = 0 at z
  have e := (M.tr_adjoint_sq_eq_zero r).mp (by rw [z]; simp)
  calc
    _ = fromBlocks _ _ _ _ := (fromBlocks_toBlocks _).symm
    _ = _ := by
      congr 1
      · change lᴴ * r = 0
        rw [e, Matrix.mul_zero]
      · change rᴴ * l = 0
        simp [e]

variable {v : Tree}

abbrev Angle.left (t : Angle M U (w.pair v)) : Angle M U w := t.sub Sum.inl

abbrev sidelight : Test (w.pair v).channel → Test w.channel := Studio.along Sum.inl

lemma sidelight_pos {A} (h : A ∈ tests (w.pair v).channel) :
    sidelight A ∈ tests w.channel := cutback_pos _ h

attribute [local instance_reducible] Sheet.tensor
namespace Camera
variable (a : Camera U Λ H) (t : Angle M U (w.pair v))

lemma aim_left (A) (i) :
    (a.aim t.beam A i).toBlocks₁₁ = a.aim t.left.beam (sidelight A) i :=
  (a.aim_sub t (w := w) Sum.inl i Sum.inl (fun _ => rfl) A).symm

lemma aim_only {A} (h : A ∈ tests (w.pair v).channel) (k : Studio.leftOnly A) (i) :
    a.aim t.beam A i = fromBlocks (a.aim t.left.beam (sidelight A) i) 0 0 0 := by
  rw [← a.aim_left]
  apply psd_block (a.aim_pos _ h i)
  refine (a.aim_sub t (w := v) Sum.inr i Sum.inr (fun _ => rfl) A).symm.trans ?_
  have e : Studio.along (w := v) Sum.inr A = 0 :=
    funext fun b => Matrix.ext fun x y => (k b x _).1
  simp [e,aim]

end Camera

lemma sidelights [DecidableEq (w.pair v).channel] :
    ∃ A ∈ tests (w.pair v).channel, ∃ B ∈ tests (w.pair v).channel,
      A + B = 1 ∧ Studio.leftOnly A ∧ sidelight A = sidelight (1 : Test (w.pair v).channel) := by
  let d (x y : ℝ) (i : (w.pair v).channel) := Sum.elim (fun _ => x) (fun _ => y) i.1
  let f x y : Test (w.pair v).channel := fun _ => diagonal (d x y)
  have pos (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : f x y ∈ tests _ := by
    intro b
    simp [sym,f]
    rw [← add_smul,show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]
    exact PosSemidef.diagonal (d := d x y) (by rintro ⟨_ | _, _⟩; exact hx; exact hy)
  refine ⟨f 1 0,pos _ _ zero_le_one le_rfl,f 0 1,pos _ _ le_rfl zero_le_one,?_,?_,?_⟩
  · funext b
    ext i j
    simp [f,diagonal_apply,Matrix.one_apply]
    split
    · rcases i with ⟨_ | _, _⟩ <;> simp [d]
    · simp
  · intro b i j
    by_cases h : Tree.snd i = j
    · subst j
      simp [f,d,Tree.snd]
    · simp [f,h,Ne.symm h]
  · ext b i j
    simp [sidelight,Studio.along,f,d,diagonal_apply,Matrix.one_apply]

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
