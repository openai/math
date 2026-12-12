import Mathlib.Topology.CWComplex.Classical.Finite
import OAI.Geometry.Skein.FramedTube

/-!
Cell decompositions in dimensions at most two give an alternating cell count. The product of two
circles has one vertex, two edges and one face.
-/

/-! It suffices to *exhibit* cellulations with their actual counts. -/

namespace OAI.Topology.SurfaceCells

noncomputable section
open Set Filter Metric _root_.Topology
open scoped BigOperators Classical

abbrev Cube (n : ℕ) := Fin n → ℝ

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {s r : Set X}

structure Decomposition (s : Set X) where
  cell : ℕ → Type
  finite : ∀ n, Finite (cell n)
  empty_of_two_lt : ∀ n, 2 < n → IsEmpty (cell n)
  characteristicMap : ∀ n, cell n → PartialEquiv (Cube n) X
  source (n) (a) : (characteristicMap n a).source = ball 0 1
  continuousOn n a : ContinuousOn (characteristicMap n a) (closedBall 0 1)
  continuousOn_symm n a : ContinuousOn (characteristicMap n a).symm (characteristicMap n a).target
  covering (x : X) : x ∈ s ↔ ∃ n a, x ∈ characteristicMap n a '' closedBall 0 1
  unique_cell n a m b : ¬ Disjoint (characteristicMap n a).target (characteristicMap m b).target →
    (⟨n, a⟩ : Sigma cell) = ⟨m, b⟩
  boundary n a x : x ∈ sphere 0 1 → ∃ (m : ℕ) (_ : m < n) (b : cell m), characteristicMap n a x ∈ characteristicMap m b '' closedBall 0 1

namespace Decomposition
variable (N : Decomposition s)

instance finite_cell (n : ℕ) : Finite (N.cell n) := N.finite n

/-- q of a no-input-ball undotted representative, using the supplied cellulation. -/
def negativeEuler : ℤ :=
  - ((Nat.card (N.cell 0) : ℤ) - (Nat.card (N.cell 1) : ℤ) + (Nat.card (N.cell 2) : ℤ))

end Decomposition

end

end OAI.Topology.SurfaceCells

namespace OAI.Topology.SurfaceCells

noncomputable section
open Set Filter Metric _root_.Topology Real

open OAI.Geometry.Skein

namespace Torus

private def basepoint := Circle.exp π

private def openArc := ({basepoint}ᶜ : Set Circle)

private def angle : PartialEquiv ℝ Circle where
  toFun v := Circle.exp (v * π)
  invFun z := Complex.arg z / π
  source := {x| |x| < 1}
  target := openArc
  map_source' x hx := by
    have he := abs_lt.mp (show |x| < 1 from hx)
    change Circle.exp (x*π) ≠ Circle.exp π
    intro h; apply lt_irrefl π
    calc
      π = Complex.arg (Circle.exp π) := (Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl).symm
      _ = Complex.arg (Circle.exp (x*π)) := by rw [h]
      _ = x * π := Circle.arg_exp (by nlinarith [he.1, Real.pi_pos]) (by nlinarith [he.2, Real.pi_pos])
      _ < π := by nlinarith [he.2, Real.pi_pos]
  map_target' z h := by
    change |Complex.arg (z:ℂ) / π| < 1
    rw [abs_lt, lt_div_iff₀ Real.pi_pos, div_lt_one Real.pi_pos, neg_one_mul]
    exact ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) (by
      intro e
      apply h; show z = Circle.exp π; rw [← e, Circle.exp_arg])⟩
  left_inv' x hx := by
    have he := abs_lt.mp (show |x| < 1 from hx)
    rw [Circle.arg_exp (by nlinarith [he.1, Real.pi_pos]) (by nlinarith [he.2, Real.pi_pos]),
      mul_div_cancel_right₀ x (ne_of_gt Real.pi_pos)]
  right_inv' z _ := by rw [div_mul_cancel₀ _ (ne_of_gt Real.pi_pos),Circle.exp_arg]

private lemma continuous_angle : Continuous angle :=
  Circle.exp.continuous.comp (continuous_id.mul continuous_const)

private lemma continuousOn_angle_symm : ContinuousOn angle.symm angle.target := by
  intro z h
  have hv : (z : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr
    ⟨fun e => h (show z = Circle.exp π by rw [← e, Circle.exp_arg]), Circle.coe_ne_zero z⟩
  exact ((Complex.continuousAt_arg hv).comp continuous_subtype_val.continuousAt).div_const _
    |>.continuousWithinAt

private lemma surjOn_angle (z : Circle) : ∃ x : ℝ, |x| ≤ 1 ∧ angle x = z := by
  by_cases h : z ∈ angle.target
  · exact ⟨_, (show |angle.symm z| < 1 from angle.map_target h).le, angle.right_inv h⟩
  change ¬z ≠ basepoint at h
  use 1; refine ⟨by simp, ?_⟩
  rw [not_not.mp h]; unfold basepoint; change Circle.exp (1*π) = _; rw [one_mul]

private lemma angle_end (x : ℝ) (h : |x| = 1) : angle x = basepoint := by
  change Circle.exp (x*π) = Circle.exp π
  apply Circle.exp_eq_exp.2
  rcases le_total x 0 with hx|hx
  · rw [abs_of_nonpos hx] at h; use -1; push_cast; rw [show x = -1 by linarith]; ring
  rw [abs_of_nonneg hx] at h; use 0; simp [h]

private lemma mem_cube {n} (x : Cube n) : x ∈ ball (0 : Cube n) 1 ↔ ∀ i, |x i| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]; simp only [Real.norm_eq_abs]

private lemma mem_closedCube {n} (x : Cube n) : x ∈ closedBall (0 : Cube n) 1 ↔ ∀ i, |x i| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; simp only [Real.norm_eq_abs]

private lemma exists_boundary_coordinate {n} (x : Cube n) (hx : x ∈ sphere 0 1) : ∃ i, |x i| = 1 := by
  have hi : ∀ i, |x i| ≤ 1 := (mem_closedCube x).1 (sphere_subset_closedBall hx)
  by_contra! h
  have hz : dist x 0 < 1 := (mem_cube x).2 (fun i => lt_of_le_of_ne (hi i) (h i))
  exact hz.ne hx

private def vertex : PartialEquiv (Cube 0) Geometry.Skein.Torus where
  toFun _ := (basepoint, basepoint)
  invFun _ := 0
  source := ball 0 1
  target := {basepoint} ×ˢ {basepoint}
  map_source' _ _ := ⟨rfl, rfl⟩
  map_target' _ _ := by simp
  left_inv' _ _ := Subsingleton.elim ..
  right_inv' _ h := Prod.ext (Eq.symm (show _ = basepoint from h.1)) (Eq.symm (show _ = basepoint from h.2))

private def horizontal : PartialEquiv (Cube 1) Geometry.Skein.Torus where
  toFun v := (angle (v 0), basepoint)
  invFun z _ := angle.symm z.1
  source := ball 0 1
  target := angle.target ×ˢ {basepoint}
  map_source' x hx := ⟨angle.map_source ((mem_cube x).1 hx 0), rfl⟩
  map_target' _ hx := (mem_cube _).2 fun _ => angle.map_target hx.1
  left_inv' x hx := funext fun j => (angle.left_inv ((mem_cube x).1 hx 0)).trans
    (congrArg x (Subsingleton.elim 0 j))
  right_inv' _ h := Prod.ext (angle.right_inv h.1) (Eq.symm (show _ = basepoint from h.2))

private lemma continuous_horizontal : Continuous horizontal :=
  (continuous_angle.comp (continuous_apply _)).prodMk continuous_const

private lemma continuousOn_horizontal_symm : ContinuousOn horizontal.symm horizontal.target :=
  continuousOn_pi.mpr fun _ => continuousOn_angle_symm.comp continuous_fst.continuousOn
    (fun _ h => h.1)

private def vertical : PartialEquiv (Cube 1) Geometry.Skein.Torus where
  toFun v := (basepoint, angle (v 0))
  invFun z _ := angle.symm z.2
  source := ball 0 1
  target := {basepoint} ×ˢ angle.target
  map_source' x hx := ⟨rfl, angle.map_source ((mem_cube x).1 hx 0)⟩
  map_target' _ hx := (mem_cube _).2 fun _ => angle.map_target hx.2
  left_inv' x hx := funext fun j => (angle.left_inv ((mem_cube x).1 hx 0)).trans
    (congrArg x (Subsingleton.elim 0 j))
  right_inv' _ h := Prod.ext (Eq.symm (show _ = basepoint from h.1)) (angle.right_inv h.2)

private lemma continuous_vertical : Continuous vertical :=
  continuous_const.prodMk (continuous_angle.comp (continuous_apply _))

private lemma continuousOn_vertical_symm : ContinuousOn vertical.symm vertical.target :=
  continuousOn_pi.mpr fun _ => continuousOn_angle_symm.comp continuous_snd.continuousOn
    (fun _ h => h.2)

private def rectangle : PartialEquiv (Cube 2) Geometry.Skein.Torus where
  toFun v := (angle (v 0), angle (v 1))
  invFun z := ![angle.symm z.1, angle.symm z.2]
  source := ball 0 1
  target := angle.target ×ˢ angle.target
  map_source' x hx := ⟨angle.map_source ((mem_cube x).1 hx 0), angle.map_source ((mem_cube x).1 hx 1)⟩
  map_target' x hx := (mem_cube _).2 (by
    intro i; fin_cases i
    · exact (show |angle.symm x.1|<1 from angle.map_target hx.1)
    · exact (show |angle.symm x.2|<1 from angle.map_target hx.2))
  left_inv' x hx := by
    funext i; fin_cases i <;> [exact angle.left_inv ((mem_cube x).1 hx 0); exact angle.left_inv ((mem_cube x).1 hx 1)]
  right_inv' x h := Prod.ext (angle.right_inv h.1) (angle.right_inv h.2)

private lemma continuous_rectangle : Continuous rectangle :=
  (continuous_angle.comp (continuous_apply _)).prodMk
    (continuous_angle.comp (continuous_apply _))

private lemma continuousOn_rectangle_symm : ContinuousOn rectangle.symm rectangle.target := by
  apply continuousOn_pi.mpr
  intro i; fin_cases i
  · exact continuousOn_angle_symm.comp continuous_fst.continuousOn (fun _ h => h.1)
  exact continuousOn_angle_symm.comp continuous_snd.continuousOn (fun _ h => h.2)

private inductive Cell : ℕ → Type
| vertex : Cell 0
| horizontal : Cell 1
| vertical : Cell 1
| face : Cell 2

private def characteristicMap : (n : ℕ) → Cell n → PartialEquiv (Cube n) Geometry.Skein.Torus
| _, .vertex => vertex
| _, .horizontal => horizontal
| _, .vertical => vertical
| _, .face => rectangle

-- Encode the cells for disjointness check using which `basepoint` coordinates.
private def cellOf (p : Geometry.Skein.Torus) : Σ n, Cell n :=
  open scoped Classical in
  if p.1 ∈ angle.target then
    if p.2 ∈ angle.target then ⟨2, .face⟩ else ⟨1, .horizontal⟩
  else if p.2 ∈ angle.target then ⟨1, .vertical⟩ else ⟨0, .vertex⟩

private lemma cellOf_eq {n : ℕ} (k : Cell n) (x : Geometry.Skein.Torus)
    (h : x ∈ (characteristicMap n k).target) :
    cellOf x = ⟨n, k⟩ := by
  cases k
  · change x.1 = basepoint ∧ x.2 = basepoint at h
    unfold cellOf
    rw [ite_eq_right (fun g => g h.1), ite_eq_right (fun g => g h.2)]
  · change x.1 ∈ angle.target ∧ x.2 = basepoint at h
    unfold cellOf; rw [ite_eq_left h.1, ite_eq_right (fun g => g h.2)]
  · change x.1 = basepoint ∧ x.2 ∈ angle.target at h
    unfold cellOf; rw [ite_eq_right (fun g => g h.1), ite_eq_left h.2]
  · change x.1 ∈ angle.target ∧ x.2 ∈ angle.target at h
    unfold cellOf; rw [ite_eq_left h.1, ite_eq_left h.2]

private def vertexEquiv : Cell 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .vertex
  left_inv x := by cases x; rfl
  right_inv _ := rfl

private def edgeEquiv : Cell 1 ≃ Bool where
  toFun | .horizontal => false | .vertical => true
  invFun b := if b then .vertical else .horizontal
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

private def faceEquiv : Cell 2 ≃ Unit where
  toFun _ := ()
  invFun _ := .face
  left_inv x := by cases x; rfl
  right_inv _ := rfl

def decomposition : Decomposition (univ : Set Geometry.Skein.Torus) where
  cell := Cell
  finite
    | 0 => Finite.of_equiv _ vertexEquiv.symm
    | 1 => Finite.of_equiv _ edgeEquiv.symm
    | 2 => Finite.of_equiv _ faceEquiv.symm
    | n+3 => by have : IsEmpty (Cell (n+3)) := ⟨fun _ => by contradiction⟩; infer_instance
  empty_of_two_lt n h := ⟨by intro p; cases p <;> omega⟩
  characteristicMap := characteristicMap
  source n a := by cases a <;> rfl
  continuousOn n a := by
    cases a
    · exact continuousOn_const
    · exact continuous_horizontal.continuousOn
    · exact continuous_vertical.continuousOn
    · exact continuous_rectangle.continuousOn
  continuousOn_symm n a := by
    cases a
    · exact continuousOn_const
    · exact continuousOn_horizontal_symm
    · exact continuousOn_vertical_symm
    · exact continuousOn_rectangle_symm
  covering := by
    rintro ⟨x, y⟩; refine ⟨fun _ => ?_, fun _ => trivial⟩
    obtain ⟨u, hu, rfl⟩ := surjOn_angle x; obtain ⟨v, hv, rfl⟩ := surjOn_angle y
    exact ⟨2, .face, ![u, v], (mem_closedCube _).2 (by intro i; fin_cases i <;> [exact hu; exact hv]), rfl⟩
  unique_cell n a m b h := not_not.mp (fun hn => h (Set.disjoint_left.mpr
    (fun x ha hb => hn ((cellOf_eq a x ha).symm.trans (cellOf_eq b x hb)))))
  boundary n a x h := by
    obtain ⟨i, hi⟩ := exists_boundary_coordinate x h
    have hh := (mem_closedCube x).1 (sphere_subset_closedBall h)
    cases a
    · exact Fin.elim0 i
    · refine ⟨0, by decide, .vertex, 0, by simp, Prod.ext ?_ rfl⟩
      exact (angle_end _ (show |x 0| = 1 by rwa [← Subsingleton.elim i 0])).symm
    · refine ⟨0, by decide, .vertex, 0, by simp, Prod.ext rfl ?_⟩
      exact (angle_end _ (show |x 0| = 1 by rwa [← Subsingleton.elim i 0])).symm
    fin_cases i
    · exact ⟨1, by decide, .vertical, (fun _ => x 1), (mem_closedCube _).2 (fun _ => hh 1), Prod.ext (angle_end (x 0) hi).symm rfl⟩
    exact ⟨1, by decide, .horizontal, (fun _ => x 0), (mem_closedCube _).2 (fun _ => hh 0), Prod.ext rfl (angle_end (x 1) hi).symm⟩

lemma card_cells : Nat.card (decomposition.cell 0) = 1 ∧ Nat.card (decomposition.cell 1) = 2 ∧
    Nat.card (decomposition.cell 2) = 1 :=
  ⟨(Nat.card_congr vertexEquiv).trans (by simp), (Nat.card_congr edgeEquiv).trans (by simp),
    (Nat.card_congr faceEquiv).trans (by simp)⟩

@[simp] lemma negativeEuler_eq_zero : decomposition.negativeEuler = 0 := by
  rw [Decomposition.negativeEuler, card_cells.1, card_cells.2.1, card_cells.2.2]; norm_num

end Torus

end

end OAI.Topology.SurfaceCells
