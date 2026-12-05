module

public import OAI.Yamabe.Continuation.PartnerEquation
import OAI.Yamabe.Continuation.InvariantPair
import OAI.Yamabe.Continuation.InvariantActions
import OAI.Yamabe.Gauge.ActionDifferential
import OAI.Yamabe.Gauge.PairIndex

namespace OAI

/-!
# The fixed layer

Use the action of the quotient gauge group on fixed configurations to make a
new layer. It again meets all the hypotheses. In particular it has negative
virtual dimension because we add 1 to the assumed low fixed-space index, and
therefore the orientation condition for this layer is vacuous.

Its equations are exactly the old equations restricted to fixed points. Thus
the new layer is a `FixedStratum`.
-/

noncomputable section

namespace Yamabe.Continuation.PerturbedEquations.CentralQuotient
open Yamabe Manifolds Gauge Filter Topology
open scoped ContDiff Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

private theorem slice_smooth
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → X → Y}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (t : ℝ) :
    ContDiff ℝ ∞ (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private theorem continuous_lin
    {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : AffineAction G X) {f : ℝ → X → Y}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    Continuous (fun z : ℝ × X => Degree.linearization a (f z.1) z.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun z : ℝ × X => f z.1)) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hD : Continuous (fun z : ℝ × X => fderiv ℝ (f z.1) z.2) :=
    (h.fderiv (n := ∞) contDiff_snd (by simp)).continuous
  exact continuous_induced_rng.mpr ((a.continuous_velocity.comp continuous_snd).prodMk hD)

section fixed

variable {I : Type}
    {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
    {l : EquationLayer I} {Utri : Set l.X} {c : K →G l.G} {j : K}
    (h : CircleStabilizer l Utri c j) (g : l.RegularEquation)

local notation "Uop" => (l.a.lin (c j) : l.X →L[ℝ] l.X)
local notation "V" => (l.b.lin (c j) : l.Y →L[ℝ] l.Y)

variable {d : CircleQuotient c}
    {a : AffineAction d.H (Fixed (l.a.lin (c j) : l.X →L[ℝ] l.X))}
    {b : SmoothRepresentation d.H (Fixed (l.b.lin (c j) : l.Y →L[ℝ] l.Y))}
    (ha : LiftedAction d l.a a) (hb : LiftedRepresentation d l.b b)
    {f : l.X → l.Y}

local notation "red" => (fun F : l.X → l.Y => fun x : Fixed Uop => proj V (F x))

omit [LieGroup K] in
private theorem red_smooth {F : ℝ → l.X → l.Y}
    (hs : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => red (F t))) :=
  (proj V).contDiff.comp (hs.comp (contDiff_fst.prodMk
    ((Fixed Uop).subtypeL.contDiff.comp contDiff_snd)))

omit [LieGroup K] in
private theorem red_der (hs : ContDiff ℝ ∞ f) (x : Fixed Uop) :
    fderiv ℝ (red f) x = proj V ∘L fderiv ℝ f x ∘L (Fixed Uop).subtypeL :=
  ((proj V).hasFDerivAt.comp x
    (((hs.differentiable (by simp)) x.val).hasFDerivAt.comp x
      (Fixed Uop).subtypeL.hasFDerivAt)).fderiv

omit [LieGroup K] in
private theorem red_compact (hs : ContDiff ℝ ∞ f) (x : Fixed Uop)
    (hc : IsCompactOperator (fderiv ℝ f x)) :
    IsCompactOperator (fderiv ℝ (red f) x) := by
  rw [red_der hs x]
  exact (hc.comp_clm (Fixed Uop).subtypeL).clm_comp (proj V)

include h

private theorem commute (he : Degree.Equivariant l.a l.b f) (x) :
    f (Uop x) = V (f x) := by
  simpa only [AffineAction.act, h.shift_eq_zero, add_zero] using! he (c j) x

private theorem deriv_commute (he : Degree.Equivariant l.a l.b f)
    (hs : ContDiff ℝ ∞ f) (x : Fixed Uop) (y : l.X) :
    fderiv ℝ f x (Uop y) = V (fderiv ℝ f x y) := by
  have hf := (hs.differentiable (by simp) x.val).hasFDerivAt
  have hv := (V).hasFDerivAt.comp x.val hf
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Uop x) :=
    (fixed_coe Uop x).symm ▸ hf
  have hu := hf'.comp x.val (Uop).hasFDerivAt
  rw [show f ∘ Uop = V ∘ f from funext (commute h he)] at hu
  exact congrArg (· y) (hu.unique hv)

include hb

private theorem red_eq (he : Degree.Equivariant l.a l.b f) (x) :
    ((red f x : Fixed V) : l.Y) = f x := by
  apply coe_proj_of_fix hb.invol
  rw [← commute h he, x.property]

include ha

private theorem red_equivariant (he : Degree.Equivariant l.a l.b f) :
    Degree.Equivariant a b (red f) := by
  intro k x
  obtain ⟨g, rfl⟩ := d.surjective k
  apply Subtype.ext
  rw [red_eq h hb he, hb.lin, ha.act, red_eq h hb he, he]

include g

private theorem red_pair (t) (x : Fixed Uop) :
    (Degree.linearization a (red (l.f t)) x).IsFredholm ∧
      (Degree.linearization a (red (l.f t)) x).index =
      (fixedPair Uop V (Degree.linearization l.a (l.f t) x)).index + 1 := by
  have r := g.fredholmEquation t
  have hp := fixed_good ha.invol hb.invol (ha.vel_fixed x)
    (deriv_commute h r.equiv r.sm x) (r.fredholm x)
  refine remove_gauge hp _ d.ι d.π d.split d.rank ?_ (red_der r.sm x)
  refine ContinuousLinearMap.ext fun ξ => ?_
  change a.velocity x ξ = proj Uop (l.a.velocity x (d.ι ξ))
  rw [← ha.vel, proj_coe ha.invol]

local notation "ind" =>
  (OperatorPair.index (fixedPair Uop V (Degree.linearization l.a (l.f 0) 0)) + 1)

private theorem red_raw (t) : Degree.FredholmEquation a b (red (l.f t)) ind where
  aGood := ha.regular_action (g.fredholmEquation t).aGood
  bGood := hb.compact_derivative (g.fredholmEquation t).bGood
  equiv := red_equivariant h ha hb (g.fredholmEquation t).equiv
  sm := slice_smooth (red_smooth g.smooth) t
  fredholm := fun x => (red_pair h g ha hb t x).1
  index := fun x =>
    (OperatorPair.index_constant (continuous_lin a (red_smooth g.smooth))
      (fun y => (red_pair h g ha hb y.1 y.2).1) (t, x) (0, 0)).trans
      (red_pair h g ha hb 0 0).2

/-- All the ingredients assembled. -/
private theorem finish : Nonempty (FixedStratum l Utri) := by
  let k : EquationLayer I := {
    G := d.H
    X := Fixed Uop
    Y := Fixed V
    a := a
    b := b
    d := ind
    f := fun t => red (l.f t)
    probe := fun i t => red (l.probe i t)
    U := Subtype.val ⁻¹' Utri
  }
  have cold : k.index < 0 := by
    change ind + 1 < 0
    have := h.fixed_index_bound
    omega
  have good : k.RegularEquation := {
    fredholmEquation := red_raw h g ha hb
    orient := fun hge => (not_le_of_gt cold hge).elim
    smooth := red_smooth g.smooth
    probe_smooth := fun i => red_smooth (g.probe_smooth i)
    probe_equivariant := fun i t => red_equivariant h ha hb (g.probe_equivariant i t)
    probe_compact := fun i t x =>
      red_compact (slice_smooth (g.probe_smooth i) t) x (g.probe_compact _ _ _)
    openU := h.tri_open.preimage continuous_subtype_val
    stable := ha.stable h.tri_stable
    free := fun x hx => ha.free x (h.stab x hx)
    span := h.span
  }
  obtain ⟨F, emb, eq⟩ := ha.embedding
  have eval (s) (p) (x : Fixed Uop) :
      ((k.eval s p x : Fixed V) : l.Y) = l.eval s p x := by
    change (Fixed V).subtypeL
      (red (l.f (s.time p)) x + ∑ i, s.weight i p • red (l.probe (s.labels i) (s.time p)) x) = _
    unfold EquationLayer.eval
    rw [map_add, map_sum]
    refine congrArg₂ (· + ·) (red_eq h hb (g.fredholmEquation _).equiv x)
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul]
    exact congrArg _ (red_eq h hb (g.probe_equivariant _ _) x)
  refine ⟨⟨k, good, cold, F ∘ Subtype.val, emb.comp IsEmbedding.subtypeVal, ?_, ?_⟩⟩
  · rw [h.split]
    ext q
    constructor
    · rintro ⟨⟨q, x, hx, rfl⟩, rfl⟩
      exact ⟨x, ⟨hx, fun h' => h'.2 x.property⟩, (eq x).symm⟩
    · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
      have fx : x ∈ Fixed Uop := by
        by_contra hn
        exact hxs ⟨hx, hn⟩
      let y : Fixed Uop := ⟨x, fx⟩
      exact ⟨⟨a.orbitProjection y, y, hx, rfl⟩, eq y⟩
  · intro s p q
    constructor
    · rintro ⟨x, _, hx, he⟩
      change Fixed Uop at x
      exact ⟨x, (eq x).symm.trans (congrArg F hx), (eval s p x).symm.trans (congrArg Subtype.val he)⟩
    · rcases q with ⟨q, y, hy, rfl⟩
      rintro ⟨x, hx, he⟩
      change Fixed Uop at y
      obtain ⟨g, rfl⟩ := l.a.q_eq_q.mp (hx.trans (eq y)).symm
      exact ⟨a.act (d.q g) y, good.stable (d.q g) hy, a.q_act _ _,
        Subtype.ext ((eval _ _ _).trans ((congrArg (l.eval s p) (ha.act g y)).trans he))⟩

end fixed

public theorem partner {I : Type}
    {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K] [CompactSpace K]
    {l : EquationLayer I} {Utri : Set l.X} {c : K →G l.G} {j : K}
    (h : CircleStabilizer l Utri c j) (g : l.RegularEquation) : Nonempty (FixedStratum l Utri) := by
  obtain ⟨d⟩ := quotient c h.injective h.central h.rank
  have ej : c j * c j = 1 := by rw [← map_mul, h.sq, map_one]
  obtain ⟨_, ha⟩ := exists_actLift d l.a _ ej (h.central j)
    (h.shift_eq_zero j) h.shift_eq_zero h.config_fixed
  obtain ⟨_, hb⟩ := exists_repLift d l.b _ ej (h.central j) h.eq_fixed
  exact finish h g ha hb

end Yamabe.Continuation.PerturbedEquations.CentralQuotient

end
end OAI

namespace OAI

public section

namespace Yamabe.Continuation.PerturbedEquations
open Manifolds

theorem CircleStabilizer.partner {I : Type}
    {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K] [CompactSpace K]
    {l : EquationLayer I} {Utri : Set l.X} {c : K →G l.G} {j : K}
    (h : CircleStabilizer l Utri c j) (g : l.RegularEquation) : Nonempty (FixedStratum l Utri) :=
  CentralQuotient.partner h g

end Yamabe.Continuation.PerturbedEquations

end

end OAI
