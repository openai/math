module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.LinearAction

/-!
# Displacement under a signed swap

A product of three rectangular shears exchanges the blocks. This identity
bounds the distance under the linear action by upper shear displacements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open CAT Circuit Matrix Filter
open scoped Topology

theorem shear_product {R α β : Type*} [Ring R]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {g : Matrix β α R} {h : Matrix α β R} (he : InversePair g h) :
    Matrix.fromBlocks 1 g 0 1 * Matrix.fromBlocks 1 0 (-h) 1 * Matrix.fromBlocks 1 g 0 1 =
      Matrix.fromBlocks g 0 0 (-h) * (Equiv.sumComm β α).pmat R := by
  simp [fromBlocks_multiply, he.left, he.right, Equiv.mul_pmat]

namespace Microstates

variable [StateSpace.Facts] [Ready] [GLAction] {α β : Type}
variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable (d : Microstates)

/-- Displacement at y ⊗ x of the upper gate of g. -/
def shearDist (g : Matrix β α ℂ) (x : d.Pad α) (y : d.Pad β) : ℝ :=
  dist (d.gl (Matrix.fromBlocks 1 g 0 1) (d.tensor y x)) (d.tensor y x)

omit [GLAction] in
theorem shearDist_nonneg (g : Matrix β α ℂ) (x : d.Pad α) (y : d.Pad β) :
    0 ≤ d.shearDist g x y :=
  dist_nonneg

theorem shearDist_neg (g : Matrix β α ℂ) (x : d.Pad α) (y : d.Pad β) :
    d.shearDist (-g) x y = d.shearDist g x y := by
  unfold shearDist
  rw [← dist_gl d (.upper g), gl_gl d (.upper g), dist_comm]

theorem shearDist_lower (g : Matrix β α ℂ) (x : d.Pad α) (y : d.Pad β) :
    dist (d.gl (fromBlocks 1 0 g 1) (d.tensor x y)) (d.tensor x y) =
      d.shearDist g x y := by
  have E : fromBlocks 1 0 g 1 = (fromBlocks 1 g 0 1).submatrix
      (Equiv.sumComm α β) (Equiv.sumComm α β) := by
    simp
  rw [E, gl_submatrix d (.upper g), tensor_comm]
  nth_rewrite 1 [← tensor_comm d y x]
  change dist (d.reindex _ _) (d.reindex (Equiv.sumComm α β).symm _) = _
  rw [dist_reindex]
  rfl

theorem dist_gl_mul_self {A A' B B' : Matrix α α ℂ}
    (ha : InversePair A A') (hb : InversePair B B') (x : d.Pad α) :
    dist (d.gl (A * B) x) x ≤ dist (d.gl A x) x + dist (d.gl B x) x := by
  rw [gl_mul d ha hb, add_comm, ← dist_gl d ha (d.gl B x)]
  exact dist_triangle ..

theorem dist_gl_le_shearDist {g : Matrix β α ℂ} {h : Matrix α β ℂ}
    (he : InversePair g h) (x : d.Pad α) (y : d.Pad β) :
    dist (d.gl g x) y ≤ 2 * d.shearDist g x y + d.shearDist h y x := by
  have U := InversePair.upper g
  have L := InversePair.lower (-h)
  have H := (d.dist_gl_mul_self (U.mul L) U (d.tensor y x)).trans
    (add_le_add_left (d.dist_gl_mul_self U L (d.tensor y x)) _)
  rw [shear_product he, gl_mul d (he.fromBlocks he.symm.neg) (.pmat _), gl_pmat, tensor_comm,
      gl_tensor d he he.symm.neg, shearDist_lower, shearDist_neg] at H
  rw [two_mul, add_right_comm]
  refine le_trans ?_ H
  simpa only [splitGrade_tensor] using d.dist_leftGrade (d.tensor (d.gl g x) (d.gl (-h) y)) (d.tensor y x)

open StateSpace

theorem Realizes.shearDist {d : Microstates} (g : Matrix β α ℂ) {x : d.Pad α} {y : d.Pad β}
    {a b} (hx : Realizes a x) (hy : Realizes b y) :
    Tendsto (fun n => displacement (ComplexDigits.round gᵀ) (b n) (a n)) filt
      (𝓝 (d.shearDist g x y)) := by
  have ht := hy.tensor hx
  refine ((ht.gl_upper g).dist ht).congr (fun n => ?_)
  let e : ComplexDigits (n+n) β × ComplexDigits (n+n) α ⇝ ComplexDigits (n+n) (β ⊕ α) := (ComplexDigits.binary (n+n) β α).toEquiv.symm
  let s := shear (ComplexDigits.round (n := n+n) gᵀ)
  have he : (e ⨟ upGate n g) = (s ⨟ e) := by
    apply Equiv.ext
    intro i
    exact show e (s (e.symm (e i))) = e (s i) from by rw [e.symm_apply_apply]
  unfold busTensor displacement
  rw [← run_seq, he, run_seq, dist_run]

omit [StateSpace.Facts] [Ready] [GLAction] in
private theorem disp_le {A : StateSpace} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) (b y : A X) (a x : A Y) :
    displacement f y x ≤ displacement f b a + 2 * (dist x a + dist y b) := by
  have ht := dist_triangle4 (run (shear f) (y ⊠ x)) (run (shear f) (b ⊠ a)) (b ⊠ a) (y ⊠ x)
  rw [dist_run, dist_comm (b ⊠ a)] at ht
  unfold displacement
  linarith only [ht, dist_pack_le y b x a]

/-- A finite shear estimate through larger radii controls the pad shear,
paying for any errors in approximating the pad states by embedded ones. -/
theorem shearDist_le {r : ℕ} (g : Matrix β α ℂ) (x : d.Pad α) (y : d.Pad β)
    {a : d.A (Board r α)} {b : d.A (Board r β)} {C : ℝ}
    (hc : ∀ᶠ n in filt, displacement (ComplexDigits.round gᵀ) (d.grow b n) (d.grow a n) ≤ C) :
    d.shearDist g x y ≤ C + 2 * (dist x.val (d.embed a) + dist y.val (d.embed b)) := by
  have hx := UL.Lim.dist x.realizes (d.lim_embed a)
  have hy := UL.Lim.dist y.realizes (d.lim_embed b)
  apply le_of_tendsto_of_tendsto (x.realizes.shearDist g y.realizes)
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (hx.add hy)))
  filter_upwards [hc] with n hn
  exact (disp_le ..).trans (add_le_add_left hn _)

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel
