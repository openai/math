module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial.Waver
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.InkUtils

/-!
# Witnessing a shift after a small wrap
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}

namespace Dial
variable (d : Dial T G U W)

variable (p : Leaf T A X) (q : Leaf T B Y) (x : W.Cut)
variable {J : Type} (t : J → A → G)

@[implicit_reducible]
def shift : Shift J X W where
  x := x
  sh j := d.lever p (t j)

variable (e : Equiv.Perm (A × B))

omit [Coherent R] in
lemma pull_shift (j) :
    ((d.shift p x t).pull ((p ⊗ₚ q).go (p ⊗ₚ q) e.symm)).sh j =
      d.lever (p ⊗ₚ q) (fun z => t j (e z).1) := by
  dsimp only [Shift.pull, shift, lever]
  spell ((p ⊗ₚ q) ⊗ₚ d.leaf)
  rintro ⟨z,w⟩
  change (e.symm (e z), _) = _
  rw [Equiv.symm_apply_apply]
  rfl

variable (s : J → B → G)

/-- Reduction of substitution witness to control of residual waver with a still mask. -/
lemma shifter (L : BS X) (h : L.Clean) (hf : d.Still (p ⊗ₚ q) (L ⊗ₛ 0))
    {a : ℝ} (hcost : ∀ j, d.waver (p ⊗ₚ q) (ind x) (L ⊗ₛ 0)
      (fun z => t j (e z).1 * (s j z.2)⁻¹) ≤ a) :
    (d.shift p x t).Witness ((p ⊗ₚ q).go (p ⊗ₚ q) e.symm)
      (fun j => d.swipe x q (s j)) a := by
  refine ⟨L,h.free,h.mean,?_,?_⟩
  · intro j
    rw [pull_shift, hf]
  intro j
  dsimp only [Shot.view, Shift.shot]
  rw [pull_shift]
  change ((d.tug (ind x) _ _ _).mv (assoc ..)).d₁ _ ≤ a
  rw [d₁_comm, ← d.tug_ind_left p L q, d₁_mv, waver_div]
  exact hcost j

/-- Approximate factoring of the residual after recoding. -/
def Wraps [Finite A] [Nonempty A] [Finite B] [Nonempty B] (w u : ℝ) :=
  ∀ j : J, ∃ (g : A × B → A) (v k : A → G), Fair g ∧
    (∀ z, t j (e z).1 * (s j z.2)⁻¹ = v z.1 * k (g z)) ∧
    fuzz w Prod.fst g ≤ 1/u^10

variable {i : Ink T} [i.Good] {u : ℝ}

private lemma woration [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (hw : Wraps t e s i.w u) (hu : 1 ≤ u) (hc : d.Calm x i u)
    (l : Pen) (hl : i.err (p ⊗ₚ q) Prod.fst (i.scan (p ⊗ₚ q) Prod.fst l) ≤ 1/u^10)
    (j : J) :
    d.waver (p ⊗ₚ q) ((ind x).scale (1/u^4))
      (i.scan (p ⊗ₚ q) Prod.fst l)
      (fun z => t j (e z).1 * (s j z.2)⁻¹) ≤ 8/u^7 := by
  obtain ⟨g,v,k,hg,hf,hz⟩ := hw j
  have hu' : 0 < u := by linarith
  let r := p ⊗ₚ q
  obtain ⟨l',hl'⟩ := i.err_approx r g (show 0 < 1/u^10 by positivity)
  have hcost : (i.scan r Prod.fst l).d₁ (i.scan r g l') ≤ 3/u^10 := by
    apply (d₁_le ..).trans
    apply (i.d_le_err _ _ _ Fair.fst hg).trans
    linear_combination hz + hl + hl'
  rw [funext hf]
  apply (d.waver_mul r (fun z => v z.1) _ _ (fun z => k (g z))).trans
  apply (add_le_add (hc r Fair.fst v l hl)
    (d.waver_move r _ _ _ (i.scan r g l'))).trans
  apply (add_le_add le_rfl (add_le_add (hc r hg k l' hl')
    (mul_le_mul_of_nonneg_left hcost (by norm_num)))).trans
  have : 3/u^10 ≤ 3/u^7 := by gcongr; norm_num
  linear_combination 2*this

/-- Recoding, then performing word shifts; the pure-probe shifts
are valid targets if residuals approximately depend only on the word. -/
lemma witness [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (hw : Wraps t e s i.w u) (hu : 1 ≤ u) (hc : d.Calm x i u) :
    (d.shift p x t).Witness ((p ⊗ₚ q).go (p ⊗ₚ q) e.symm)
      (fun j => d.swipe x q (s j)) (8/u^3) := by
  have hu' : 0 < u := by linarith
  have hnn : 0 ≤ u^4 := by positivity
  obtain ⟨l,hl⟩ := i.err_approx (p ⊗ₚ q) Prod.fst (show 0 < 1/u^10 by positivity)
  apply d.shifter _ _ _ _ _ _ _ ((i.clean_scan p (fun a => a) l).scale hnn)
  · rw [← zero_scale (A := Y) (u^4), ← tensor_scale, i.scan_tensor_zero p q]
    exact (d.still_scan _ i _ _).scale _
  intro j
  rw [← zero_scale (A := Y) (u^4), ← tensor_scale, i.scan_tensor_zero p q]
  have := mul_le_mul_of_nonneg_left (d.woration p q x t e s hw hu hc l hl j) hnn
  rw [← waver_scale _ _ _ _ _ hnn, scale_scale _ (by positivity) hnn,
      show u^4 * (1/u^4) = 1 by field_simp, scale_one,
      show u^4*(8/u^7) = 8/u^3 by field_simp] at this
  exact this
end Dial
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
