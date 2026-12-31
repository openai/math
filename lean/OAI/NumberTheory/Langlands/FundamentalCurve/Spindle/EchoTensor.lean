module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Splice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Interference

/-!
# Second gap on splices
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

namespace Splice

private lemma moment {ι : Type} {κ : ι → Type} [Fintype ι] [∀ i, Fintype (κ i)]
    (p : ι → ℝ) (q : ∀ i, κ i → ℝ) (u v : ι → ℝ) (U V : ∀ i, κ i → ℝ)
    (hq : ∀ i, ∑ j, q i j = 1)
    (a b c d) (ha : ∑ i, p i * u i = a) (hb : ∑ i, p i * v i = b)
    (hc : ∀ i, ∑ j, q i j * U i j = c) (hd : ∀ i, ∑ j, q i j * V i j = d) :
    ∑ i, ∑ j, p i * q i j * ((u i + U i j) * (v i + V i j)) =
    (∑ i, p i * (u i * v i)) + (∑ i, p i * ∑ j, q i j * (U i j * V i j)) + a*d + b*c := by
  rw [← ha, ← hb, Finset.sum_mul, Finset.sum_mul]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc (p i) (q i _), ← Finset.mul_sum, add_comm (u i), add_comm (v i)]
  rw [moment_add _ (hq i) (u i) (v i) (U i) (V i), hc, hd]
  ring

namespace Valid

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
variable {X Y : C} {l : Sleeve S X} {t : Sheet S Y} {g : Splice l t}
variable (h : g.Valid)
include h

lemma gap (A B : M.Sq (l.s.slot ⊕ t.slot)) :
    g.trunk.gap A B =
    l.gap (A.submatrix Sum.inl Sum.inl) (B.submatrix Sum.inl Sum.inl) +
    ∑ i, l.prob i * (g.branch i).gap (A.submatrix Sum.inr Sum.inr) (B.submatrix Sum.inr Sum.inr) := by
  let AL := A.submatrix Sum.inl Sum.inl
  let BL := B.submatrix Sum.inl Sum.inl
  let AR := A.submatrix Sum.inr Sum.inr
  let BR := B.submatrix Sum.inr Sum.inr
  let i₀ := h.left.nonempty.some
  let r := g.branch i₀
  let a := M.eval l.mean AL
  let b := M.eval l.mean BL
  let c := M.eval r.mean AR
  let d := M.eval r.mean BR
  let L : S.Laws := Booth.laws
  have branch :=
    moment l.prob (fun i => (g.branch i).prob)
      (fun i => M.eval (l.slope i) AL) (fun i => M.eval (l.slope i) BL)
      (fun i j => M.eval ((g.branch i).slope j) AR) (fun i j => M.eval ((g.branch i).slope j) BR)
      (fun i => (h.right i).sum_prob)
      a b c d (l.slope_avg L _) (l.slope_avg L _)
      (fun i => (g.branch i).slope_avg L _) (fun i => (g.branch i).slope_avg L _)
  have both :=
    moment l.plate (fun _ => r.plate)
      (fun i => M.eval (l.s.mean i) AL) (fun i => M.eval (l.s.mean i) BL)
      (fun _ j => M.eval (t.mean j) AR) (fun _ j => M.eval (t.mean j) BR)
      (fun _ => (h.right i₀).sum_plate)
      a b c d (h.left.sector_avg L _) (h.left.sector_avg L _)
      (fun _ => (h.right i₀).sector_avg L _) (fun _ => (h.right i₀).sector_avg L _)
  rw [← Finset.sum_mul, h.left.sum_plate, one_mul] at both
  have rect (i j) (Z : M.Sq (l.s.slot ⊕ t.slot)) :
      M.eval (g.trunk.s.mean (i,j)) Z =
      M.eval (l.s.mean i) (Z.submatrix Sum.inl Sum.inl) +
        M.eval (t.mean j) (Z.submatrix Sum.inr Sum.inr) :=
    eval_block ..
  unfold Sleeve.gap
  simp only [mul_sub, Finset.sum_sub_distrib]
  let sec := ∑ j, r.plate j * (M.eval (t.mean j) AR * M.eval (t.mean j) BR)
  have hm : ∑ i, l.prob i * sec = sec := by rw [← Finset.sum_mul, h.left.sum_prob, one_mul]
  erw [hm]
  refine Eq.trans ?_ ((congrArg₂ (· - ·) both branch).trans (by ring))
  congr 1
  · erw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [rect, rect, h.plate i₀]
  · rw [g.sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases he : g.trunk.F.mass (g.key i j) = 0
    · have z : g.trunk.prob (g.key i j) = 0 := by rw [Sleeve.prob, he, zero_div]
      rw [← g.prob, z, zero_mul, zero_mul]
    · rw [g.prob, h.slope he, h.slope he]

lemma echo (x y : M.Probe (l.s.slot ⊕ t.slot)) :
    g.trunk.echo x y =
    l.echo (x ∘ Sum.inl) (y ∘ Sum.inl) +
      ∑ i, l.prob i * (g.branch i).echo (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  simp only [Sleeve.echo, mul_sub, Finset.sum_sub_distrib,
    mul_left_comm _ M.a⁻¹, ← Finset.mul_sum]
  erw [h.gap, h.gap]
  rw [mul_add, add_sub_add_comm]; rfl

end Valid
end Splice

omit [Measured C] [LengthComplete C] in
lemma Pure.tensor {X Y : C} {s : Sheet S X} {t : Sheet S Y}
    (x y : M.Probe (s.slot ⊕ t.slot))
    (h : Pure s (x ∘ Sum.inl) (y ∘ Sum.inl))
    (k : Pure t (x ∘ Sum.inr) (y ∘ Sum.inr)) : Pure (s.tensor t) x y := by
  rintro ⟨i,j⟩
  change Pastel (M.mix (Matrix.fromBlocks (s.mean i) 0 0 (t.mean j)) x y)
  unfold ModeAlg.mix
  simp [Fintype.sum_sum_type]
  exact (h i).add (k j)

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
