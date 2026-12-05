module

public import OAI.Yamabe.Clutching.CurvaturePairing
public import OAI.Yamabe.Manifolds.Form.Linearity
import OAI.Yamabe.Manifolds.Bundle.FormCurvature
import OAI.Yamabe.Clutching.InvariantPairing
import Mathlib.Tactic.Module

namespace OAI

/-!
# Chern–Simons transgression

For the triangle formula we cyclically average the result of
calculating the exterior derivative of the corner form using each
of the three connections.

For the main transgression, we rewrite the edge form by the Simpson
quadrature in terms of the two endpoint curvatures and the midpoint
curvature. Each of the three terms of its exterior derivative is
simple via the Bianchi identity.
-/

public section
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

variable [FiniteDimensional ℝ E] [RegularModel X ⊤]

namespace Pairing

/-- Standard pointwise hypotheses. -/
structure SmoothDomain (B : Bundle X G) (s : Set X) (x : X) : Prop where
  hx : x ∈ s
  ud : UniqueDiffOnLeaves s
  regular_bundle : B.RegularWithin ⊤ s x

/-- Exterior covariant derivative on adjoint-valued forms. -/
private abbrev twist (B : Bundle X G) (A : Connection X G)
    (a : Form X (Lie G) p) : Set X → Form X (Lie G) (p+1) :=
  B.ad.covariantExteriorWithin (Connection.ad G A) a

abbrev scal (X : Type) [TopologicalSpace X] [Space X] [Model X E] (p : ℕ) :=
  (1 : VectorBundle X ℝ).forms p

variable (P : Pairing G) {n : ℕ∞}
  {a : Form X (Lie G) p} {b : Form X (Lie G) q}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
private theorem vw_w
    (ha : (B.ad.forms p).SmoothSectionWithin n a s x)
    (hb : (B.ad.forms q).SmoothSectionWithin n b s x) :
    (scal X (p+q)).SmoothSectionWithin n (P.w a b) s x :=
  Bundle.SmoothSectionWithin.alternatingTensors_wedge_equivariant (Q := B) (ρ := Lie.Ad G) (σ := Lie.Ad G)
    ha hb 1 P.pair P.invariant

omit [FiniteDimensional ℝ E] in
private theorem dw (ctx : SmoothDomain B s x) (A : Connection X G)
    (ha : (B.ad.forms p).SmoothSectionWithin 1 a s x)
    (hb : (B.ad.forms q).SmoothSectionWithin 1 b s x) :
    exteriorDerivativeWithin (P.w a b) s x =
      Alternating.castDegree (by omega) (Alternating.wedge P.pair (twist B A a s x) (b x) :) +
      (-1 : ℝ)^p • Alternating.wedge P.pair (a x) (twist B A b s x) :=
  Bundle.exteriorDerivativeWithin_wedge_invariant A ctx.hx ctx.ud ctx.regular_bundle.self (Lie.Ad G) (Lie.Ad G) P.pair P.invariant ha hb

omit [FiniteDimensional ℝ E] in
private theorem vw_curv (n : ℕ∞) (ctx : SmoothDomain B s x)
    (h : B.SmoothConnectionWithin (n+1) A s x) :
    (B.ad.forms 2).SmoothSectionWithin n (B.curvatureWithin A s) s x :=
  h.curvatureWithin n ctx.hx ctx.ud (ctx.regular_bundle.of_le le_top)

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
private theorem vw_delta (h0 : B.SmoothConnectionWithin n A₀ s x)
    (h1 : B.SmoothConnectionWithin n A₁ s x) :
    (B.ad.forms 1).SmoothSectionWithin n (delta G A₀ A₁) s x :=
  (h1.sub h0).alternatingTensors_of1

omit [FiniteDimensional ℝ E] in
theorem vw_four (ctx : SmoothDomain B s x) (h : B.SmoothConnectionWithin (n+1) A s x) :
    (scal X 4).SmoothSectionWithin n (P.characteristicForm B A s) s x :=
  (P.vw_w (vw_curv n ctx h) (vw_curv n ctx h)).const_smul _

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem vw_corner
    (h0 : B.SmoothConnectionWithin n A₀ s x) (h1 : B.SmoothConnectionWithin n A₁ s x) (h2 : B.SmoothConnectionWithin n A₂ s x) :
    (scal X 2).SmoothSectionWithin n (P.cornerForm A₀ A₁ A₂) s x :=
  (P.vw_w (vw_delta h0 h1) (vw_delta h1 h2)).const_smul _

/-! ## Curvature variation -/

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
private theorem twist_smul (ctx : SmoothDomain B s x) (A : Connection X G) (t : ℝ)
    (a : Form X (Lie G) p) :
    twist B A (t • a) s x = t • twist B A a s x :=
  Bundle.covariantExteriorWithin_const_smul' _ _ ctx.hx ctx.ud t a

omit [FiniteDimensional ℝ E] in
private theorem variation (ctx : SmoothDomain B s x)
    (h0 : B.SmoothConnectionWithin 1 A₀ s x) (h1 : B.SmoothConnectionWithin 1 A₁ s x) (hA : B.SmoothConnectionWithin 1 A s x)
    (t : ℝ) :
    B.curvatureWithin (A + t • (A₁ - A₀)) s x =
      B.curvatureWithin A s x + t • twist B A (delta G A₀ A₁) s x +
      t^2 • square G (delta G A₀ A₁) x := by
  have eqf : (fun y => Alternating.of1 ((t • (A₁ - A₀)) y)) = t • delta G A₀ A₁ := by
    funext y
    simp [delta]
  rw [Bundle.curvatureWithin_add (B := t • (A₁ - A₀)) ctx.hx ctx.ud (ctx.regular_bundle.of_le le_top) hA
    ((h1.sub h0).const_smul t)]
  change _ + square G (fun y => Alternating.of1 ((t • (A₁ - A₀)) y)) x = _
  rw [eqf, square_smul, ← twist_smul ctx]

omit [FiniteDimensional ℝ E] in
private theorem twist_start (ctx : SmoothDomain B s x)
    (h0 : B.SmoothConnectionWithin 1 A₀ s x) (h1 : B.SmoothConnectionWithin 1 A₁ s x) :
    twist B A₀ (delta G A₀ A₁) s x =
      B.curvatureWithin A₁ s x - B.curvatureWithin A₀ s x - square G (delta G A₀ A₁) x := by
  have h := variation ctx h0 h1 h0 1
  simp only [one_pow, one_smul, add_sub_cancel] at h
  rw [h]
  abel

omit [FiniteDimensional ℝ E] in
private theorem twist_end (ctx : SmoothDomain B s x)
    (h0 : B.SmoothConnectionWithin 1 A₀ s x) (h1 : B.SmoothConnectionWithin 1 A₁ s x) :
    twist B A₁ (delta G A₀ A₁) s x =
      B.curvatureWithin A₁ s x - B.curvatureWithin A₀ s x + square G (delta G A₀ A₁) x := by
  have h := variation ctx h0 h1 h1 (-1)
  simp only [neg_one_sq, one_smul, neg_one_smul, neg_sub, add_sub_cancel] at h
  rw [h]
  abel

/-! ## Triangle transgression -/

omit [FiniteDimensional ℝ E] in
private theorem dr_corner_vertex (ctx : SmoothDomain B s x)
    (h0 : B.SmoothConnectionWithin 1 A₀ s x) (h1 : B.SmoothConnectionWithin 1 A₁ s x) (h2 : B.SmoothConnectionWithin 1 A₂ s x) :
    exteriorDerivativeWithin (P.cornerForm A₀ A₁ A₂) s x = (2 : ℝ) • (
      Alternating.wedge P.pair (delta G A₁ A₂ x)
        (B.curvatureWithin A₁ s x - B.curvatureWithin A₀ s x + square G (delta G A₀ A₁) x) -
      Alternating.wedge P.pair (delta G A₀ A₁ x)
        (B.curvatureWithin A₂ s x - B.curvatureWithin A₁ s x - square G (delta G A₁ A₂) x)) := by
  have ha := vw_delta h0 h1
  have hb := vw_delta h1 h2
  rw [cornerForm, exteriorDerivativeWithin_const_smul' ctx.hx ctx.ud,
    P.dw ctx A₁ ha hb, twist_end ctx h0 h1, twist_start ctx h1 h2,
    pow_one, neg_one_smul, P.wedge_symm21, sub_eq_add_neg]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Exterior derivative of the corner form. -/
theorem dr_corner (ctx : SmoothDomain B s x)
    (h0 : B.SmoothConnectionWithin 1 A₀ s x) (h1 : B.SmoothConnectionWithin 1 A₁ s x) (h2 : B.SmoothConnectionWithin 1 A₂ s x) :
    exteriorDerivativeWithin (P.cornerForm A₀ A₁ A₂) s x =
      P.transgressionForm B A₀ A₁ s x + P.transgressionForm B A₁ A₂ s x - P.transgressionForm B A₀ A₂ s x := by
  rw [sub_eq_add_neg, ← Pi.neg_apply, ← P.edge_swap]
  have hG := P.dr_corner_vertex ctx h0 h1 h2
  have hH := P.dr_corner_vertex ctx h1 h2 h0
  have hF := P.dr_corner_vertex ctx h2 h0 h1
  rw [← P.corner_cyclic] at hH
  rw [P.corner_cyclic] at hF
  exact triangle_derivative (Alternating.wedgeL P.pair)
    (F := B.curvatureWithin A₀ s x) (G := B.curvatureWithin A₁ s x) (H := B.curvatureWithin A₂ s x)
    (qa := square G (delta G A₀ A₁) x)
    (qb := square G (delta G A₁ A₂) x)
    (qc := square G (delta G A₂ A₀) x)
    (delta_cycle A₀ A₁ A₂ x) hG hH hF

/-! ## Simpson formula -/

private def avg_conn (A₀ A₁ : Connection X G) : Connection X G :=
  A₀ + (2⁻¹ : ℝ) • (A₁ - A₀)

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
private theorem chernWeil_avg (h0 : B.SmoothConnectionWithin n A₀ s x)
    (h1 : B.SmoothConnectionWithin n A₁ s x) :
    B.SmoothConnectionWithin n (avg_conn A₀ A₁) s x :=
  h0.add ((h1.sub h0).const_smul _)

omit [FiniteDimensional ℝ E] in
/-- Expanding curvature at the midpoint determines both midpoint
curvature and the covariant derivative of delta there. -/
private theorem avg_expansion (ctx : SmoothDomain B s x)
    (h0 : B.SmoothConnectionWithin 1 A₀ s x) (h1 : B.SmoothConnectionWithin 1 A₁ s x) :
    B.curvatureWithin (avg_conn A₀ A₁) s x =
      (2⁻¹ : ℝ) • (B.curvatureWithin A₀ s x + B.curvatureWithin A₁ s x) -
      (4⁻¹ : ℝ) • square G (delta G A₀ A₁) x ∧
    twist B (avg_conn A₀ A₁) (delta G A₀ A₁) s x =
      B.curvatureWithin A₁ s x - B.curvatureWithin A₀ s x := by
  have hm := chernWeil_avg h0 h1
  have hF := variation ctx h0 h1 hm (-(2⁻¹))
  have hG := variation ctx h0 h1 hm (2⁻¹)
  rw [show avg_conn A₀ A₁ + (-(2⁻¹) : ℝ) • (A₁ - A₀) = A₀ by unfold avg_conn; module] at hF
  rw [show avg_conn A₀ A₁ + (2⁻¹ : ℝ) • (A₁ - A₀) = A₁ by unfold avg_conn; module] at hG
  exact solve_mid hF hG

omit [FiniteDimensional ℝ E] in
/-- Simpson expression as a germ (ready to differentiate). -/
private theorem edge_germ (ctx : SmoothDomain B s x)
    (h0 : B.SmoothConnectionWithin 1 A₀ s x) (h1 : B.SmoothConnectionWithin 1 A₁ s x) :
    P.transgressionForm B A₀ A₁ s =ᶠ[𝓝[s] x] (2/3 : ℝ) • (
      P.w (delta G A₀ A₁) (B.curvatureWithin A₀ s) +
      (4 : ℝ) • P.w (delta G A₀ A₁) (B.curvatureWithin (avg_conn A₀ A₁) s) +
      P.w (delta G A₀ A₁) (B.curvatureWithin A₁ s)) := by
  filter_upwards [self_mem_nhdsWithin, ctx.regular_bundle.eventually,
    h0.eventually ctx.ud (ctx.regular_bundle.of_le le_top),
    h1.eventually ctx.ud (ctx.regular_bundle.of_le le_top)]
    with y hy hB h0y h1y
  exact edge_simpson (Alternating.wedgeL P.pair) (delta G A₀ A₁ y)
    (avg_expansion ⟨hy, ctx.ud, hB⟩ h0y h1y).1

omit [FiniteDimensional ℝ E] in
theorem vw_edge (ctx : SmoothDomain B s x)
    (h0 : B.SmoothConnectionWithin (n+1) A₀ s x) (h1 : B.SmoothConnectionWithin (n+1) A₁ s x) :
    (scal X 3).SmoothSectionWithin n (P.transgressionForm B A₀ A₁ s) s x := by
  have hn : 1 ≤ n+1 := le_add_self
  have ha := (vw_delta h0 h1).of_le (show n ≤ n+1 from self_le_add_right _ _)
  apply Bundle.SmoothSectionWithin.congr_of_eventuallyEq_of_mem _
    (P.edge_germ ctx (h0.of_le hn) (h1.of_le hn)) ctx.hx
  have vf := P.vw_w ha (vw_curv n ctx h0)
  have vm := P.vw_w ha (vw_curv n ctx (chernWeil_avg h0 h1))
  have vg := P.vw_w ha (vw_curv n ctx h1)
  exact ((vf.add (vm.const_smul _)).add vg).const_smul _

/-! ## Edge transgression -/

omit [LieGroup G] [FiniteDimensional ℝ E] in
private theorem dr_simpson (ctx : SmoothDomain B s x)
    {f m g : Form X ℝ 3}
    (vf : (scal X 3).SmoothSectionWithin 1 f s x)
    (vm : (scal X 3).SmoothSectionWithin 1 m s x)
    (vg : (scal X 3).SmoothSectionWithin 1 g s x) :
    exteriorDerivativeWithin (f + (4 : ℝ) • m + g) s x =
      exteriorDerivativeWithin f s x + (4 : ℝ) • exteriorDerivativeWithin m s x + exteriorDerivativeWithin g s x := by
  have v4 : (scal X 3).SmoothSectionWithin 1 ((4 : ℝ) • m) s x := vm.const_smul _
  have vs : (scal X 3).SmoothSectionWithin 1 (f + (4 : ℝ) • m) s x := vf.add v4
  rw [exteriorDerivativeWithin_add' ctx.hx ctx.ud vs vg, exteriorDerivativeWithin_add' ctx.hx ctx.ud vf v4, exteriorDerivativeWithin_const_smul' ctx.hx ctx.ud]

omit [FiniteDimensional ℝ E] in
private theorem dw_bianchi (ctx : SmoothDomain B s x)
    {a : Form X (Lie G) 1} (ha : (B.ad.forms 1).SmoothSectionWithin 1 a s x)
    (hA : B.SmoothConnectionWithin 2 A s x) :
    exteriorDerivativeWithin (P.w a (B.curvatureWithin A s)) s x =
      Alternating.wedge P.pair (twist B A a s x) (B.curvatureWithin A s x) := by
  have h : twist B A (B.curvatureWithin A s) s x = 0 :=
    Bundle.bianchiWithin ctx.hx ctx.ud (ctx.regular_bundle.of_le le_top) hA
  rw [P.dw ctx A ha (vw_curv 1 ctx hA), h, Alternating.wedge_zero_right, smul_zero, add_zero]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Exterior derivative of the edge form. -/
theorem dr_edge (ctx : SmoothDomain B s x)
    (h0 : B.SmoothConnectionWithin 2 A₀ s x) (h1 : B.SmoothConnectionWithin 2 A₁ s x) :
    exteriorDerivativeWithin (P.transgressionForm B A₀ A₁ s) s x = P.characteristicForm B A₁ s x - P.characteristicForm B A₀ s x := by
  have hm := chernWeil_avg h0 h1
  have h0' := h0.of_le one_le_two
  have h1' := h1.of_le one_le_two
  have ha := vw_delta h0' h1'
  have vf := P.vw_w ha (vw_curv 1 ctx h0)
  have vm := P.vw_w ha (vw_curv 1 ctx hm)
  have vg := P.vw_w ha (vw_curv 1 ctx h1)
  rw [exteriorDerivativeWithin_congr ctx.hx (P.edge_germ ctx h0' h1'),
    exteriorDerivativeWithin_const_smul' ctx.hx ctx.ud, dr_simpson ctx vf vm vg]
  obtain ⟨hav, ht⟩ := avg_expansion ctx h0' h1'
  rw [P.dw_bianchi ctx ha h0, P.dw_bianchi ctx ha hm, P.dw_bianchi ctx ha h1,
    twist_start ctx h0' h1', ht, twist_end ctx h0' h1']
  exact trans_simpson (Alternating.wedgeL P.pair) P.wedge_symm22 hav

end Pairing
end Yamabe.Clutching.CharacteristicForms

end

end

end OAI
