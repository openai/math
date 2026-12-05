module

public import OAI.Yamabe.Manifolds.Bundle.Curvature
public import OAI.Yamabe.Manifolds.Alternating.LowDegree
public import OAI.Yamabe.Manifolds.Lie.Bracket
public import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative
import Mathlib.Tactic.Module

namespace OAI

/-!
General Chern–Weil forms, for a Lie group and an invariant symmetric
pairing on its Lie algebra. Definitions and basics.
-/

@[expose] public section
noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Clutching.CharacteristicForms
open Manifolds Set Filter Topology
open scoped Yamabe.NormedInstances

variable
  {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set X} {x : X} {B : Bundle X G} {A A₀ A₁ A₂ : Connection X G}
  {p q : ℕ}

variable (G) in
/-- Invariant symmetric bilinear form on the Lie algebra. -/
structure Pairing where
  pair : Lie G →L[ℝ] Lie G →L[ℝ] ℝ
  symm : ∀ x y, pair x y = pair y x
  invariant : ∀ g x y, pair (Lie.Ad G g x) (Lie.Ad G g y) = pair x y

namespace Pairing
variable (P : Pairing G)

/-- Infinitesimal version of Ad-invariance, rearranged. -/
theorem pair_ad (x y z : Lie G) :
    P.pair (Lie.ad G x y) z = P.pair x (Lie.ad G y z) := by
  have h := SmoothGroupHom.dLie_link₂ (Lie.Ad G) (Lie.Ad G) (1 : G →G (ℝ ≃L[ℝ] ℝ))
    P.pair P.invariant y x z
  rw [SmoothGroupHom.dLie_one, zero_apply, zero_apply] at h
  rw [Lie.ad_skew G x y, map_neg, neg_apply]
  exact (eq_neg_of_add_eq_zero_right h.symm).symm

theorem flip_pair : P.pair.flip = P.pair :=
  ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => P.symm _ _

theorem wedge_skew11 (a b : Alternating E (Lie G) 1) :
    Alternating.wedge P.pair a b = - Alternating.wedge P.pair b a := by
  rw [Alternating.wedge_comm, P.flip_pair]
  rw [Nat.mul_one, pow_one, neg_one_smul]
  rfl

private theorem eq_zero_neg {V : Type} [AddCommGroup V] [Module ℝ V]
    {v : V} (hv : -v = v) : v = 0 := by
  have he : v + v = 0 := (congrArg (· + v) hv.symm).trans (neg_add_cancel v)
  calc
    v = (1/2 : ℝ) • (v + v) := by module
    _ = _ := by rw [he, smul_zero]

theorem wedge_self1 (a : Alternating E (Lie G) 1) :
    Alternating.wedge P.pair a a = 0 :=
  eq_zero_neg (P.wedge_skew11 _ _).symm

theorem wedge_symm21 (a : Alternating E (Lie G) 2) (b : Alternating E (Lie G) 1) :
    Alternating.wedge P.pair a b = Alternating.wedge P.pair b a := by
  rw [Alternating.wedge_comm, P.flip_pair, show (-1 : ℝ)^(2*1) = 1 by norm_num, one_smul]
  rfl

theorem wedge_symm22 (a b : Alternating E (Lie G) 2) :
    Alternating.wedge P.pair a b = Alternating.wedge P.pair b a := by
  rw [Alternating.wedge_comm, P.flip_pair, show (-1 : ℝ)^(2*2) = 1 by norm_num, one_smul]
  rfl

/-- Pair two adjoint-valued forms. -/
def w (a : Form X (Lie G) p) (b : Form X (Lie G) q) : Form X ℝ (p+q) :=
  fun x => Alternating.wedge P.pair (a x) (b x)

variable (G)

/-- Connection difference. -/
def delta (A₀ A₁ : Connection X G) : Form X (Lie G) 1 :=
  fun x => Alternating.of1 (A₁ x - A₀ x)

/-- Half of wedge-bracket square. -/
def square (a : Form X (Lie G) 1) : Form X (Lie G) 2 :=
  fun x => (2⁻¹ : ℝ) • Alternating.wedge (Lie.ad G) (a x) (a x)

variable {G}

/-- Degree-four characteristic form. -/
def characteristicForm (B : Bundle X G) (A : Connection X G) (s : Set X) : Form X ℝ 4 :=
  (2 : ℝ) • P.w (B.curvatureWithin A s) (B.curvatureWithin A s)

/-- Transgression 3-form. -/
def transgressionForm (B : Bundle X G) (A₀ A₁ : Connection X G) (s : Set X) : Form X ℝ 3 :=
  (2 : ℝ) • P.w (delta G A₀ A₁)
    (B.curvatureWithin A₀ s + B.curvatureWithin A₁ s - (3⁻¹ : ℝ) • square G (delta G A₀ A₁))

/-- Transgression 2-form. -/
def cornerForm (A₀ A₁ A₂ : Connection X G) : Form X ℝ 2 :=
  (2 : ℝ) • P.w (delta G A₀ A₁) (delta G A₁ A₂)

/-! ## Algebra -/

theorem delta_swap : delta G A₁ A₀ = -delta G A₀ A₁ := by
  funext x
  simp only [Pi.neg_apply, delta, ← Alternating.of1_neg, neg_sub]

theorem delta_cycle (A₀ A₁ A₂ : Connection X G) (x) :
    delta G A₂ A₀ x = -(delta G A₀ A₁ x + delta G A₁ A₂ x) := by
  simp only [delta, ← Alternating.of1_add, ← Alternating.of1_neg]
  congr 1
  abel

theorem square_apply (a : Form X (Lie G) 1) (x) (v : Fin 2 → E) :
    square G a x v = Lie.ad G (a x ![v 0]) (a x ![v 1]) := by
  rw [square, ContinuousAlternatingMap.smul_apply, Alternating.wedge_one_one,
    Lie.ad_skew G _ (Alternating.to1 (a x) (v 0)),
    Alternating.apply_eq_to1 _ ![v 0], Alternating.apply_eq_to1 _ ![v 1],
    Matrix.cons_val_zero, Matrix.cons_val_zero]
  module

theorem square_neg (a : Form X (Lie G) 1) : square G (-a) = square G a := by
  funext x
  simp [square]

theorem square_smul (t : ℝ) (a : Form X (Lie G) 1) (x) :
    square G (t • a) x = t^2 • square G a x := by
  simp only [square, Pi.smul_apply, Alternating.wedge_smul_left, Alternating.wedge_smul_right]
  rw [sq, ← smul_smul, smul_comm (2⁻¹ : ℝ), smul_comm (2⁻¹ : ℝ) t]

theorem edge_swap : P.transgressionForm B A₁ A₀ s = -P.transgressionForm B A₀ A₁ s := by
  funext x
  unfold transgressionForm
  rw [delta_swap, square_neg, add_comm (B.curvatureWithin A₁ s)]
  simp only [w, Pi.smul_apply, Pi.neg_apply, Alternating.wedge_neg_left, smul_neg]

theorem edge_self : P.transgressionForm B A A s = 0 :=
  eq_zero_neg P.edge_swap.symm

theorem corner_cyclic : P.cornerForm A₀ A₁ A₂ = P.cornerForm A₁ A₂ A₀ := by
  funext x
  simp only [cornerForm, w, Pi.smul_apply]
  rw [delta_cycle A₀ A₁ A₂, Alternating.wedge_neg_right, Alternating.wedge_add_right, P.wedge_self1,
    add_zero, P.wedge_skew11]

theorem four_zero (h : B.curvatureWithin A s x = 0) : P.characteristicForm B A s x = 0 := by
  rw [characteristicForm, Pi.smul_apply, w, h, Alternating.wedge_zero_right, smul_zero]

/-! ## Explicit evaluations -/

theorem four_eval (v : Fin 4 → E) : P.characteristicForm B A s x v =
    let F := B.curvatureWithin A s x
    4 * (P.pair (F ![v 0, v 1]) (F ![v 2, v 3]) -
         P.pair (F ![v 0, v 2]) (F ![v 1, v 3]) +
         P.pair (F ![v 0, v 3]) (F ![v 1, v 2])) := by
  rw [characteristicForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, w, Alternating.wedge_two_two,
    P.symm (B.curvatureWithin A s x ![v 2, v 3]), P.symm (B.curvatureWithin A s x ![v 1, v 3]),
    P.symm (B.curvatureWithin A s x ![v 1, v 2]), smul_eq_mul]
  dsimp only
  ring

theorem edge_eval (v : Fin 3 → E) : P.transgressionForm B A₀ A₁ s x v =
    let a := A₁ x - A₀ x
    let K := B.curvatureWithin A₀ s x + B.curvatureWithin A₁ s x - (3⁻¹ : ℝ) • square G (delta G A₀ A₁) x
    2 * (P.pair (a (v 0)) (K ![v 1, v 2]) +
         P.pair (a (v 1)) (K ![v 2, v 0]) +
         P.pair (a (v 2)) (K ![v 0, v 1])) := by
  rw [transgressionForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, w, Alternating.wedge_one_two]
  have flip (K : Alternating E (Lie G) 2) : K ![v 0, v 2] = - K ![v 2, v 0] := by
    have ht : ![v 0,v 2] = ![v 2,v 0] ∘ Equiv.swap 0 1 := by
      funext i; fin_cases i <;> simp
    rw [ht]
    exact K.toAlternatingMap.map_swap _ (by decide)
  rw [flip, map_neg, sub_neg_eq_add]
  rfl

variable [FiniteDimensional ℝ E] [RegularModel X ⊤]

omit [FiniteDimensional ℝ E] in
private theorem triv_eval_aux (a : E →L[ℝ] Lie G) {d K : Alternating E (Lie G) 2}
    (h : ∀ u w, K ![u,w] = d ![u,w] + (2/3 : ℝ) • Lie.ad G (a u) (a w)) (u v w : E) :
    2 * (P.pair (a u) (K ![v,w]) + P.pair (a v) (K ![w,u]) + P.pair (a w) (K ![u,v])) =
    2 * (P.pair (a u) (d ![v,w]) + P.pair (a v) (d ![w,u]) + P.pair (a w) (d ![u,v])) +
      4 * P.pair (a u) (Lie.ad G (a v) (a w)) := by
  simp only [h, map_add, map_smul, smul_eq_mul]
  have hc (x y z : Lie G) : P.pair x (Lie.ad G y z) = P.pair y (Lie.ad G z x) := by
    rw [P.symm, P.pair_ad]
  rw [hc (a v), hc (a w)]
  ring

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem triv_eval (_hx : x ∈ s) (_hs : UniqueDiffOnLeaves s) (v : Fin 3 → E) :
    P.transgressionForm 1 0 A s x v =
      let d := exteriorDerivativeWithin (fun y => Alternating.of1 (A y)) s x
      let a := A x
      2 * (P.pair (a (v 0)) (d ![v 1, v 2]) +
           P.pair (a (v 1)) (d ![v 2, v 0]) +
           P.pair (a (v 2)) (d ![v 0, v 1])) +
      4 * P.pair (a (v 0)) (Lie.ad G (a (v 1)) (a (v 2))) := by
  rw [P.edge_eval, Pi.zero_apply, sub_zero]
  dsimp only
  apply P.triv_eval_aux
  have hδ : delta G 0 A = fun y => Alternating.of1 (A y) := by funext y; simp [delta]
  intro u w
  rw [Bundle.curvatureWithin_zero_one, zero_add, ContinuousAlternatingMap.sub_apply, Bundle.one_curvatureWithin_apply,
    ContinuousAlternatingMap.smul_apply, square_apply, hδ]
  simp only [Alternating.of1_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  module

/-! ## Naturality -/

section Gauge
variable {B' : Bundle X G} {u : X → G}

omit [FiniteDimensional ℝ E] in
theorem wedge_map_Ad (g : G) (a : Alternating E (Lie G) p) (b : Alternating E (Lie G) q) :
    Alternating.wedge P.pair
      (Alternating.map (Lie.Ad G g).toContinuousLinearMap a)
      (Alternating.map (Lie.Ad G g).toContinuousLinearMap b) = Alternating.wedge P.pair a b := by
  exact (Alternating.map_wedge_map (ContinuousLinearMap.id ℝ ℝ) P.pair P.pair
    (Lie.Ad G g).toContinuousLinearMap (Lie.Ad G g).toContinuousLinearMap
    (fun x y => (P.invariant g x y).symm) a b).symm

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem delta_gauge :
    delta G (B.gaugeWithin B' u A₀ s) (B.gaugeWithin B' u A₁ s) x =
      Alternating.map (Lie.Ad G (u x)).toContinuousLinearMap (delta G A₀ A₁ x) := by
  rw [delta, Bundle.gaugeWithin_sub_gaugeWithin]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Alternating.of1_apply, Alternating.map_apply, delta, Alternating.of1_apply]
  rfl

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem square_gauge :
    square G (delta G (B.gaugeWithin B' u A₀ s) (B.gaugeWithin B' u A₁ s)) x =
      Alternating.map (Lie.Ad G (u x)).toContinuousLinearMap (square G (delta G A₀ A₁) x) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Alternating.map_apply, square_apply, square_apply, delta_gauge, Alternating.map_apply, Alternating.map_apply]
  exact (Lie.Ad_ad G _ _ _).symm

omit [FiniteDimensional ℝ E] in
theorem four_gauge (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hB : B.RegularWithin ⊤ s x) (hB' : B'.RegularWithin ⊤ s x) (hu : B.SmoothBundleMapWithin B' 2 u s x)
    (hA : B.SmoothConnectionWithin 1 A s x) :
    P.characteristicForm B' (B.gaugeWithin B' u A s) s x = P.characteristicForm B A s x := by
  simp only [characteristicForm, Pi.smul_apply, w]
  rw [Bundle.curvatureWithin_gaugeWithin hx hs (hB.of_le le_top) (hB'.of_le le_top) hA hu, P.wedge_map_Ad]

omit [FiniteDimensional ℝ E] in
theorem edge_gauge (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hB : B.RegularWithin ⊤ s x) (hB' : B'.RegularWithin ⊤ s x) (hu : B.SmoothBundleMapWithin B' 2 u s x)
    (h0 : B.SmoothConnectionWithin 1 A₀ s x) (h1 : B.SmoothConnectionWithin 1 A₁ s x) :
    P.transgressionForm B' (B.gaugeWithin B' u A₀ s) (B.gaugeWithin B' u A₁ s) s x = P.transgressionForm B A₀ A₁ s x := by
  simp only [transgressionForm, Pi.smul_apply, w, Pi.add_apply, Pi.sub_apply]
  rw [Bundle.curvatureWithin_gaugeWithin hx hs (hB.of_le le_top) (hB'.of_le le_top) h0 hu,
    Bundle.curvatureWithin_gaugeWithin hx hs (hB.of_le le_top) (hB'.of_le le_top) h1 hu,
    square_gauge, delta_gauge, ← Alternating.map_add_right, ← Alternating.map_smul_right, ← Alternating.map_sub_right,
    P.wedge_map_Ad]

end Gauge

section Pullback

variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [RegularModel Y ⊤]
  {f : Y → X} {t : Set Y} {y : Y}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ F] [RegularModel Y ⊤] in
theorem delta_pull :
    delta G (Connection.pullWithin f t A₀) (Connection.pullWithin f t A₁) y =
      Alternating.pull (diffWithin f t y) (delta G A₀ A₁ (f y)) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Alternating.pull_apply, delta, delta, Alternating.of1_apply, Alternating.of1_apply]
  rfl

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ F] [RegularModel Y ⊤] in
theorem square_pull :
    square G (delta G (Connection.pullWithin f t A₀) (Connection.pullWithin f t A₁)) y =
      Alternating.pull (diffWithin f t y) (square G (delta G A₀ A₁) (f y)) := by
  rw [square, square, Alternating.pull_smul, Alternating.pull_wedge, delta_pull]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem four_pull (hy : y ∈ t) (ht : UniqueDiffOnLeaves t) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 2 f t y) (hm : MapsTo f t s) (hB : B.RegularWithin ⊤ s (f y))
    (hA : B.SmoothConnectionWithin 1 A s (f y)) :
    P.characteristicForm (B.pull f) (Connection.pullWithin f t A) t y = pullFormWithin f t (P.characteristicForm B A s) y := by
  simp only [pullFormWithin, characteristicForm, Pi.smul_apply, w]
  rw [Bundle.curvatureWithin_pullWithin hy ht hs hf hm (hB.of_le le_top) hA, Alternating.pull_smul, Alternating.pull_wedge]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem edge_pull (hy : y ∈ t) (ht : UniqueDiffOnLeaves t) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 2 f t y) (hm : MapsTo f t s) (hB : B.RegularWithin ⊤ s (f y))
    (h0 : B.SmoothConnectionWithin 1 A₀ s (f y)) (h1 : B.SmoothConnectionWithin 1 A₁ s (f y)) :
    P.transgressionForm (B.pull f) (Connection.pullWithin f t A₀) (Connection.pullWithin f t A₁) t y =
      pullFormWithin f t (P.transgressionForm B A₀ A₁ s) y := by
  simp only [pullFormWithin, transgressionForm, Pi.smul_apply, w, Pi.add_apply, Pi.sub_apply]
  rw [Bundle.curvatureWithin_pullWithin hy ht hs hf hm (hB.of_le le_top) h0,
    Bundle.curvatureWithin_pullWithin hy ht hs hf hm (hB.of_le le_top) h1,
    square_pull, delta_pull, Alternating.pull_smul, Alternating.pull_wedge,
    Alternating.pull_sub, Alternating.pull_add, Alternating.pull_smul]
  rfl

end Pullback
end Pairing
end Yamabe.Clutching.CharacteristicForms

end

end

end OAI
