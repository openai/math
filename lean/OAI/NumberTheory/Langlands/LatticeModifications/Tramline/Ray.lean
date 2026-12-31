module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabBench
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stencil
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.White

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Narrow rays and prices

Pair Exchange supplement.

Any ray of rational widths with **both**:
* actual admissibility (wage eligible). Think nonnegative width
  direction, positive somewhere in each slot; an allowed starting
  width, e.g., enough through a hub color.
* positive real lift, silent correction. A sufficient criterion when
  pricing is nominal is that we have a strictly positive width
  with the same nominal.

Here: ray syntax and price redemption. We can measure on such a ray:
the mesh widths are on the *actual* ray (possibly boundary-only), and
while we use imaginary height widened to its lift for the pricing
instrument itself, we have **fare equality** with the stated ray
price. Can offset-base too (fixed width toll).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tramline
open Supply Lab

structure Ray (F : Face) where
  toll : F → ℚ
  v : F → ℚ
  w : F → ℝ

namespace Ray

variable {F : Face} {C : TriCat} (r : Ray F)
variable (P : (orthant F).Chart C)

/-- Ray validity, independently of thresholds. -/
structure Valid : Prop where
  white : F.White (F.extend r.v)
  pos : (orthant F).Pos r.w
  quiet : P.Silent (r.w - qr r.v)

/-- Width at scale `A > 0` and step index `q`. -/
def width (A q : ℚ) : F → ℚ := r.toll + q • A • r.v

theorem width_add (A q t) : r.width A (q+t) = r.width A q + t • A • r.v := by
  rw [width, width, add_smul, add_assoc]

/-- Price instrument; height along `r.w`. -/
def price (A q : ℚ) (z : ℂ) : F → ℂ :=
  -rc (qr (r.width A q)) +
    z.re • rc ((A : ℝ) • qr r.v) + z.im • ic ((A : ℝ) • r.w)

/-- Through scales, prices in a dilating compactum. -/
theorem compact (q z) :
    ∃ K, IsCompact K ∧ ∀ A ≥ (1 : ℚ), ∃ x ∈ K, (A : ℝ) • x = r.price A q z := by
  let f (s : ℝ) :=
    -(s • rc (qr r.toll) + (q : ℝ) • rc (qr r.v)) +
      z.re • rc (qr r.v) + z.im • ic r.w
  have c : Continuous f := by unfold f; fun_prop
  refine ⟨f '' Set.Icc 0 1, isCompact_Icc.image c, fun A h => ?_⟩
  have b : 1 ≤ (A : ℝ) := by exact_mod_cast h
  have a : 0 < (A : ℝ) := lt_of_lt_of_le zero_lt_one b
  refine ⟨f (A : ℝ)⁻¹, Set.mem_image_of_mem f ⟨(inv_pos.mpr a).le, inv_le_one_of_one_le₀ b⟩, ?_⟩
  unfold f price width
  have aux : ∀ (t : ℚ) (x : F → ℚ), qr (t • x) = (t : ℝ) • qr x := fun t x => by ext; simp
  simp only [map_add, aux, map_smul, smul_add, smul_neg, smul_inv_smul₀ a.ne']
  rw [smul_comm (A : ℝ) (q : ℝ), smul_comm (A : ℝ) z.re, smul_comm (A : ℝ) z.im]

private lemma formula (s : Stencil Unit F) (z : ℂ) :
    s.route (fun _ => z) = -rc (qr s.origin) +
      z.re • rc (qr (s.dir ())) + z.im • ic (qr (s.dir ())) := by
  rw [Route.formula, Stencil.route_zero, Route.lin_formula, Stencil.route_vec]
  let e : Unit → ℝ := Euler.axis ()
  have x : re (fun _ => z) = z.re • e := by
    ext ⟨⟩; simp [e, Euler.axis]
  have y : im (fun _ => z) = z.im • e := by
    ext ⟨⟩; simp [e, Euler.axis]
  rw [x, y]
  unfold e
  simp only [map_smul, rx_axis, Stencil.mat_axis, add_assoc]

variable {r P}
variable {k : ℕ} {A q : ℚ}

/-- Along a genuine ray stencil, charge at `r.price`. -/
theorem Valid.redeems (g : r.Valid P) (b : P.Bench k) (hA : 0 < A)
    {s : Stencil Unit F}
    (left : s.origin = r.width A q)
    (dir : s.dir () = A • r.v)
    {z : ℂ} (hz : 0 < z.im) :
    P.Redeems (s.route (fun _ => z)) (r.price A q z) := by
  have h : 0 < (A : ℝ) := by exact_mod_cast hA
  have aux : qr (A • r.v) = (A : ℝ) • qr r.v := by ext; simp
  rw [formula, left, dir, aux, price]
  apply Chart.Quiet.redeems _ b
  · unfold ctube
    rw [Set.mem_ofPred, orthant_nn]
    simp only [map_add, map_neg, map_smul, im_rc, im_ic, smul_zero, neg_zero, zero_add]
    intro i
    have hv : 0 ≤ r.v i := (F.extend_val r.v i) ▸ g.white.nonneg (i : Col)
    have : 0 ≤ qr r.v i := by simpa using hv
    exact mul_nonneg hz.le (mul_nonneg h.le this)
  · unfold tube
    simp only [Set.mem_ofPred, map_add, map_neg, map_smul, im_rc, im_ic,
      smul_zero, neg_zero, zero_add]
    exact (orthant F).smul hz ((orthant F).smul h g.pos)
  · rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, ← smul_sub, map_smul]
    exact ((Chart.Quiet.ic_of_silent g.quiet).real_smul _).real_smul _

end Ray
end OAI.NumberTheory.Langlands.LatticeModifications.Tramline
