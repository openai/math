module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Door
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Spin
public import OAI.NumberTheory.Langlands.Harmonic.HarmonicPull
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-! Scale inequalities. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open Analysis.Langlands

open FundamentalCurve Shadow Forms TimeGroup _root_.CategoryTheory
open scoped Ac RealInnerProductSpace
attribute [local instance low] InnerProductSpace.complexToReal

variable {n : ℕ}

section
variable {J : Type} [Group J] [TopologicalSpace J] (H : Harmonic J)

def blow (b : Fin n → TimeGroup J) : Legs n H →L[ℝ] Legs n H where
  toFun x := WithLp.toLp _ (fun i => H.pull (b i) (x i))
  map_add' := by intro _ _; ext; exact map_add _ _ _
  map_smul' := by intro _ _; ext i; exact ((H.pull (b i)).restrictScalars ℝ).map_smul _ _
  cont := by fun_prop

theorem unblow (b : Fin n → TimeGroup J) (x) :
    blow H b⁻¹ (blow H b x) = x := by
  ext i
  change H.pull (b i)⁻¹ (H.pull (b i) _) = _
  rw [← ContinuousLinearMap.comp_apply, ← H.pull_mul, mul_inv_cancel, H.pull_one]
  rfl
end

variable {k : Type} [Field k] [Points k]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} {D : Dock T k}
  [D.U.W.Laws]

structure Gale (u : Aim D) (f : D.U.G.Z → T.Z) : Prop where
  scale z : TimeGroup.scale (f z) = TimeGroup.scale z
  steer (z) {R : CommAlgCat.{0} k} {X} {ρ : R →ₐ[k] D.U.W.End X}
    (h : 0 < D.U.W.size X) (hr : (D.U.W.meter X).Rational ρ) :
    ∃ σ : R →ₐ[k] D.U.W.End X, (D.U.W.meter X).Rational σ ∧
      (∀ x, T.D.eval (f z) (B.R.view.graph (KEnd.hom (ρ x))) =
        B.R.view.graph (KEnd.hom (σ x))) ∧
      ∀ y, u (D.U.F.vWire D.U.K.meter X σ y) =
        D.U.H.pull z (u (D.U.F.vWire D.U.K.meter X ρ y))

variable [T.ProductLaws]
  {u : Aim D} {d : D.Valid} {M : Mosaic T n} {P : Plane M.S k n D.U.H}
  (h : Door d u M P)
  {f : D.U.G.Z → T.Z} (g : Gale u f)
  (b : Fin n → D.U.G.Z)

include h g

set_option backward.isDefEq.respectTransparency.types false in
private theorem two (i : Fin n) {R : CommAlgCat.{0} k} {X}
    {ρ : R →ₐ[k] D.U.W.End X}
    (hX : 0 < D.U.W.size X) (hr : (D.U.W.meter X).Rational ρ)
    (y : Phi R) :
    let w := u (D.U.F.vWire D.U.K.meter X ρ y)
    ∃ σ : R →ₐ[k] P.W.End X,
      ((P.W' i).meter X).Rational σ ∧
      (P.F i).vWire (P.m i) X σ y = P.I i w ∧
      (P.F i).vWire (P.m i) X ((P.spin (f ∘ b) X).toAlgHom.comp σ) y =
        P.I i (D.U.H.pull (b i) w) := by
  obtain ⟨ρ', hr', on, r⟩ := g.steer (b i) hX hr
  obtain ⟨σ, hs, l, k, -⟩ := h.move i hX hr
  obtain ⟨σ', hs', l', k', -⟩ := h.move i hX hr'
  refine ⟨σ, fun x => (P.rat_iff _).mp (hs x) i, k _, ?_⟩
  have eq : (P.spin (f ∘ b) X).toAlgHom.comp σ = σ' := by
    refine AlgHom.ext (fun x => KEnd.ext (M.graph_inj.mp ((P.graph _ (σ x)).symm.trans ?_)))
    rw [l, l', T.act_axis]
    exact congrArg _ (T.D.sub.incl.injective
      ((T.D.eval_of_mem _ (d.horizontal (hr x))).symm.trans (on x)))
  rw [eq, k', r]

variable [Points.HeightAPI k]
  (p : P.Valid) (e : P.r = M.colors)
include p e

private theorem echo (i) {X} (a : Cell P.W X)
    (x : Phi a.R) (w : D.U.H) :
    ⟪(P.disk (P.roll (f ∘ b) e a)).v i x, P.I i (D.U.H.pull (b i) w)⟫ =
      scale (b i) * ⟪(P.disk a).v i x, P.I i w⟫ := by
  obtain ⟨v, rfl⟩ := u.surjective w
  revert v
  refine h.unary.dense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop))
  rintro _ ⟨Y, hY, R, ρ, hr, y, rfl⟩
  obtain ⟨σ, hs, l, r⟩ := two h g b i hY hr y
  rw [← l, ← r, ← g.scale]
  exact (P.turn (f ∘ b) e i).pair (p.color i) (p.stable i) a.pos (h.positive hY)
    (P.rat a i) hs x y

private theorem upper (s : System P.disks)
    {c : ℝ} (c0 : 0 < c) (mx : ∀ i, scale (b i) ≤ c) (t) :
    P.height (PSquare.map (blow D.U.H b) t) ≤ c * P.height t := by
  refine s.shift (r := fun i => scale (b i)) ?_ t
  rintro ⟨X, a⟩
  refine ⟨⟨X, P.roll (f ∘ b) e a⟩, 𝟙 _, {
    onto := fun x => ⟨blow D.U.H b⁻¹ x, by simpa using unblow D.U.H b⁻¹ x⟩
    norm := ?_
    pos := c0
    max := mx
    fee := ?_
    test := ?_
  }⟩
  · intro i x
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact D.U.H.real_inner_pull (b i) _ _
  · intro i q
    rw [← g.scale]
    exact scale_fee (p.color i _ a.pos) (p.color i _ a.pos) (a.many p.priced)
      (P.rat a i) (P.rat (P.roll (f ∘ b) e a) i) (scale_pos _).le
      (𝟙 _) (fun y => (P.turn _ e i).height (P.rat a i y)) q
  · intro i x w
    erw [Phi.map_id x]
    exact echo h g b p e i a x _

theorem bounds (s : System P.disks)
    {a c : ℝ} (a0 : 0 < a) (c0 : 0 < c)
    (mn : ∀ i, a ≤ scale (b i)) (mx : ∀ i, scale (b i) ≤ c) (t) :
    a * P.height t ≤ P.height (PSquare.map (blow D.U.H b) t) ∧
    P.height (PSquare.map (blow D.U.H b) t) ≤ c * P.height t := by
  refine ⟨?_, upper h g b p e s c0 mx t⟩
  have z := upper h g b⁻¹ p e s (inv_pos.mpr a0)
    (fun i => by rw [Pi.inv_apply, scale_inv]; simpa using one_div_le_one_div_of_le a0 (mn i))
    (PSquare.map (blow D.U.H b) t)
  rw [← ContinuousLinearMap.comp_apply, ← PSquare.map_comp,
    show (blow D.U.H b⁻¹).comp (blow D.U.H b) = .id _ _ from
      ContinuousLinearMap.ext (unblow D.U.H b), PSquare.map_id] at z
  exact (le_inv_mul_iff₀ a0).mp z

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
