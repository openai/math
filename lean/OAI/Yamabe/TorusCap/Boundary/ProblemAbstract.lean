module
public import OAI.Yamabe.TorusCap.RelativeDegreeIdentities
import OAI.Yamabe.Gauge.RegularAction
import OAI.Yamabe.Gauge.PairIndex
import OAI.Yamabe.Degree.Linearization

namespace OAI

/-!
# Interior problem ellipticity from an augmented linear problem

This internal file handles independent-of-geometry steps in the bridge.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.TorusCap.Boundary.BoundaryProblem

open Yamabe.Manifolds Yamabe.Gauge
open Function
open scoped ContDiff

variable {p q : BoundaryAction}

/-- Alongside an interior, a linear model including an auxiliary row. -/
structure LinearizedModel (i : InteriorProblem p) where
  Z : Type
  [ZGroup : NormedAddCommGroup Z]
  [ZSpace : NormedSpace ℝ Z]
  [ZComplete : CompleteSpace Z]
  /-- Principal part of the equation linearization. -/
  d : i.Configurations →L[ℝ] i.EquationSpace
  /-- Linear part of trace. -/
  t : i.Configurations →L[ℝ] p.TraceSpace
  /-- Augmenting row. -/
  v : i.Configurations →L[ℝ] Z
  /-- Reference velocity. -/
  l : Lie i.GaugeGroup →L[ℝ] i.Configurations

namespace LinearizedModel

attribute [instance] LinearizedModel.ZGroup LinearizedModel.ZSpace LinearizedModel.ZComplete

variable {i : InteriorProblem p} {j : InteriorProblem q}

/-- Properties of a model to compare its Fredholmness with the interior
linearization at all configurations. -/
structure ModelsLinearization (b : LinearizedModel i) : Prop where
  tr_eq (x : i.Configurations) : fderiv ℝ i.traceMap x = b.t
  cmp_velocity (x : i.Configurations) : IsCompactOperator ⇑(i.action.velocity x - b.l)
  cmp_deriv (x : i.Configurations) : IsCompactOperator ⇑(fderiv ℝ i.equation x - b.d)
  dir : Bijective ((b.v ∘L b.l).prod i.gaugeTrace.dLie)

abbrev prod (b : LinearizedModel i) (c : LinearizedModel j) : LinearizedModel (i.prod j) where
  Z := b.Z × c.Z
  d := b.d.prodMap c.d
  t := b.t.prodMap c.t
  v := b.v.prodMap c.v
  l := b.l.prodMap c.l

/-- Augmented operator. -/
abbrev aug (b : LinearizedModel i) := b.d.prod b.v

/-- For each row Fredholm on incoming data, the augmented boundary problem is Fredholm. -/
def Fredholm (b : LinearizedModel i) (u : IncomingSpace p) : Prop :=
  ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    (r : p.TraceSpace →L[ℝ] D),
    (r ∘L u.traceMap).IsFredholm →
    (b.aug.prod (r ∘L b.t)).IsFredholm

/-- Joint Fredholm condition with order of targets convenient at a cut. -/
def Joint (b : LinearizedModel i) (c : LinearizedModel j) (u : IncomingSpace p)
    (u' : IncomingSpace q) : Prop :=
  ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    (r : p.TraceSpace × q.TraceSpace →L[ℝ] D),
    (r ∘L u.traceMap.prodMap u'.traceMap).IsFredholm →
    ((b.aug.prodMap c.aug).prod (r ∘L b.t.prodMap c.t)).IsFredholm

variable {b : LinearizedModel i} {c : LinearizedModel j} {u : IncomingSpace p} {u' : IncomingSpace q}

/-! ## Helpers on rearranging operators and products -/

section helpers

open ContinuousLinearMap ContinuousLinearEquiv

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma fredholm_post {f : E →L[ℝ] F} {g : E →L[ℝ] G} (hf : f.IsFredholm)
    (e : F ≃L[ℝ] G) (h : ∀ x, e (f x) = g x) : g.IsFredholm := by
  have eq : g = e.toContinuousLinearMap ∘L f :=
    (ContinuousLinearMap.ext h).symm
  rw [eq]
  exact (isFredholm_of_bijective (L := e.toContinuousLinearMap) e.bijective).comp hf

variable (E F G) in
private def rearrange : ((E × F) × G) ≃L[ℝ] ((E × G) × F) :=
  (prodAssoc ..).trans
    (((ContinuousLinearEquiv.refl ℝ E).prodCongr (prodComm ..)).trans (prodAssoc ..).symm)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
private lemma compact_pair {f : E → F} {g : E → G}
    (hf : IsCompactOperator f) (hg : IsCompactOperator g) :
    IsCompactOperator (fun x => (f x, g x)) := by
  obtain ⟨K, hK, h⟩ := hf
  obtain ⟨L, hL, h'⟩ := hg
  exact ⟨_, hK.prod hL, Filter.inter_mem h h'⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ F] [NormedSpace ℝ H] in
private lemma compact_prodMap {f : E → F} {g : G → H}
    (hf : IsCompactOperator f) (hg : IsCompactOperator g) :
    IsCompactOperator (Prod.map f g) :=
  compact_pair (hf.comp_clm (fst ℝ E G)) (hg.comp_clm (snd ℝ E G))

variable {J K : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

private lemma fredholm_left
    {f : E →L[ℝ] F} {u : E →L[ℝ] G} {g : H →L[ℝ] J} {v : H →L[ℝ] K}
    (h : ((f.prodMap g).prod (u.prodMap v)).IsFredholm) : (f.prod u).IsFredholm := by
  have both : ((f.prod u).prodMap (g.prod v)).IsFredholm :=
    fredholm_post h (.prodProdProdComm ..) (fun _ => rfl)
  exact (isFredholm_prodMap_iff.mp both).1

private lemma prodMap_comp
    (f : E →L[ℝ] F) (g : H →L[ℝ] J) (r : F →L[ℝ] G) (s : J →L[ℝ] K) :
    r.prodMap s ∘L f.prodMap g = (r ∘L f).prodMap (s ∘L g) := rfl

end helpers

/-! ## Extracting single and joint model properties -/

lemma Joint.fredholm (h : Joint b c u u') : (b.prod c).Fredholm (u.prod u') := by
  intro D _ _ _ r hr
  exact fredholm_post (h r hr)
    ((ContinuousLinearEquiv.prodProdProdComm ..).prodCongr (.refl ℝ D))
    (fun _ => rfl)

/-- Extract left Fredholmness by pairing with an auxiliary admissible row right. -/
lemma Joint.left (h : Joint b c u u') (s : q.TraceSpace →L[ℝ] u'.Space)
    (hs : LeftInverse s u'.traceMap) : b.Fredholm u := by
  intro D _ _ _ r hr
  have hs' : (s ∘L u'.traceMap).IsFredholm := by
    have eq : s ∘L u'.traceMap = ContinuousLinearMap.id .. := ContinuousLinearMap.ext hs
    rw [eq]; exact ContinuousLinearMap.isFredholm_id
  have both := h (r.prodMap s) (by rw [prodMap_comp]; exact hr.prodMap hs')
  rw [prodMap_comp] at both
  exact fredholm_left both

lemma ModelsLinearization.prod (hb : ModelsLinearization b) (hc : ModelsLinearization c)
    (hi : i.IsEquivariantProblem) (hj : j.IsEquivariantProblem) :
    ModelsLinearization (b.prod c) where
  tr_eq x := by
    change fderiv ℝ (Prod.map i.traceMap j.traceMap) x = b.t.prodMap c.t
    rw [← hb.tr_eq x.1, ← hc.tr_eq x.2]
    exact (HasFDerivAt.prodMap (p := x)
      ((hi.contDiff_tr.differentiable (by simp)) x.1).hasFDerivAt
      ((hj.contDiff_tr.differentiable (by simp)) x.2).hasFDerivAt).fderiv
  cmp_velocity x := by
    have eq : (i.prod j).action.velocity x =
        (i.action.velocity x.1).prodMap (j.action.velocity x.2) := by
      exact AffineAction.external_velocity ..
    rw [eq]
    exact compact_prodMap (hb.cmp_velocity x.1) (hc.cmp_velocity x.2)
  cmp_deriv x := by
    have eq : fderiv ℝ (i.prod j).equation x =
        (fderiv ℝ i.equation x.1).prodMap (fderiv ℝ j.equation x.2) :=
      (HasFDerivAt.prodMap (p := x)
        ((hi.contDiff_f.differentiable (by simp)) x.1).hasFDerivAt
        ((hj.contDiff_f.differentiable (by simp)) x.2).hasFDerivAt).fderiv
    rw [eq]
    exact compact_prodMap (hb.cmp_deriv x.1) (hc.cmp_deriv x.2)
  dir := by
    have eq : (i.prod j).gaugeTrace.dLie = i.gaugeTrace.dLie.prodMap j.gaugeTrace.dLie :=
      SmoothGroupHom.dLie_prodMap ..
    rw [eq]
    exact (Equiv.prodProdProdComm ..).bijective.comp (hb.dir.prodMap hc.dir)

/-! ## Augmentation on gauges -/

section orbit

variable (b) (w : BoundarySubgroup p)

/-- Gauge-direction map for a window. Its second row remembers the
infinitesimal window gauge. -/
private def orbit :
    Lie (i.Group w) →L[ℝ] (b.Z × Lie w.GroupType) :=
  (b.v ∘L b.l ∘L (i.gi w).dLie).prod (i.gw w).dLie

variable {b}

private lemma orbit_bijective (hb : b.ModelsLinearization) :
    Bijective (orbit b w) := by
  have eq : ⇑(orbit b w) = fun x => (b.v (b.l x.1.1), x.1.2) := by
    funext x
    change (b.v (b.l ((LiePullback.fstG i.gaugeTrace w.traceHom).dLie x)),
      (LiePullback.sndG i.gaugeTrace w.traceHom).dLie x) = _
    rw [LiePullback.dLie_fstG, LiePullback.dLie_sndG]
  rw [eq]
  constructor
  · intro x y e
    have e₁ : b.v (b.l x.1.1) = b.v (b.l y.1.1) := congrArg Prod.fst e
    have e₂ : x.1.2 = y.1.2 := (congrArg Prod.snd e :)
    have comm (z : Lie (i.Group w)) : i.gaugeTrace.dLie z.1.1 = w.traceHom.dLie z.1.2 := z.2
    refine Subtype.ext (Prod.ext ?_ e₂)
    apply hb.dir.injective
    exact Prod.ext e₁ ((comm x).trans ((congrArg _ e₂).trans (comm y).symm))
  · rintro ⟨z, k⟩
    obtain ⟨g, eg⟩ := hb.dir.surjective (z, w.traceHom.dLie k)
    have e₁ : b.v (b.l g) = z := congrArg Prod.fst eg
    have e₂ : i.gaugeTrace.dLie g = w.traceHom.dLie k := congrArg Prod.snd eg
    exact ⟨⟨(g, k), e₂⟩, Prod.ext e₁ rfl⟩

/-- On the pullback Lie algebra, applying the augmenting row to the
velocity is Fredholm (Dirichlet isomorphism plus compact). -/
private lemma gauge_fredholm (hb : b.ModelsLinearization) (x : i.Configurations) :
    (b.v ∘L (i.constrainedAction w).velocity x).IsFredholm := by
  rw [i.actionF_velocity]
  let π := (i.gi w).dLie
  have base : (b.v ∘L b.l ∘L π).IsFredholm := by
    have h : (ContinuousLinearMap.fst ℝ b.Z (Lie w.GroupType)).IsFredholm :=
      ContinuousLinearMap.isFredholm_fst
    exact h.comp (ContinuousLinearMap.isFredholm_of_bijective (orbit_bijective w hb))
  apply base.of_compact_sub
  have eq : (b.v ∘L i.action.velocity x ∘L π) - (b.v ∘L b.l ∘L π) =
      b.v ∘L (i.action.velocity x - b.l) ∘L π := by
    ext; simp
  rw [eq]
  exact ((hb.cmp_velocity x).comp_clm π).clm_comp b.v

end orbit

/-! ## Augmentation of the equation -/

section deriv

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {row : p.TraceSpace → H}

private lemma deriv_eq (hb : b.ModelsLinearization) (hi : i.IsEquivariantProblem)
    (hr : ContDiff ℝ ∞ row) (x : i.Configurations) :
    fderiv ℝ (i.equationWithTrace row) x =
    (fderiv ℝ i.equation x).prod (fderiv ℝ row (i.traceMap x) ∘L b.t) := by
  rw [hi.fderiv_equationWithTrace hr, hb.tr_eq]

private lemma aug_fredholm [CompleteSpace H] (hb : b.ModelsLinearization)
    (hi : i.IsEquivariantProblem) (hf : b.Fredholm u)
    (hr : ContDiff ℝ ∞ row) (hu : u.Admissible row) (x : i.Configurations) :
    ((fderiv ℝ (i.equationWithTrace row) x).prod b.v).IsFredholm := by
  rw [deriv_eq hb hi hr x]

  let r := fderiv ℝ row (i.traceMap x)
  have base : ((b.d.prod (r ∘L b.t)).prod b.v).IsFredholm :=
    fredholm_post (hf r (hu (i.traceMap x))) (rearrange ..) (fun _ => rfl)
  apply base.of_compact_sub
  have eq : ((fderiv ℝ i.equation x).prod (r ∘L b.t)).prod b.v -
        (b.d.prod (r ∘L b.t)).prod b.v =
      ((fderiv ℝ i.equation x - b.d).prod 0).prod 0 := by
    ext <;> simp
  rw [eq]
  exact compact_pair (compact_pair (hb.cmp_deriv x) isCompactOperator_zero)
    isCompactOperator_zero

/-- Corresponding bijectivity argument at a point where lower-order
errors vanish. -/
lemma ModelsLinearization.acyclic (hb : b.ModelsLinearization) (hi : i.IsEquivariantProblem)
    (hr : ContDiff ℝ ∞ row)
    {x : i.Configurations} (hl : i.action.velocity x = b.l) (hd : fderiv ℝ i.equation x = b.d)
    (ha : Bijective (b.aug.prod (fderiv ℝ row (i.traceMap x) ∘L b.t))) :
    Bijective ((b.v ∘L i.action.velocity x).prod i.gaugeTrace.dLie) ∧
    Bijective ((fderiv ℝ (i.equationWithTrace row) x).prod b.v) := by
  rw [hl, deriv_eq hb hi hr x, hd]
  exact ⟨hb.dir, (rearrange ..).bijective.comp ha⟩

end deriv

/-! ## Conclusion via gauge-Fredholm pairs -/

lemma ModelsLinearization.elliptic (hb : b.ModelsLinearization) (hi : i.IsEquivariantProblem)
    (hf : b.Fredholm u) :
    i.Elliptic u := by
  intro w r row hr hu
  refine Degree.exists_global (hi.constrainedAction w) (hi.constrainedRepresentation r)
    (hi.equivariant hr) (hi.contDiff_equationWithTrace hr.contDiff) ?_
  intro x
  exact OperatorPair.isFredholm_of_row (V := b.v)
    ((hi.equivariant hr).compact (hi.constrainedRepresentation r) x)
    (gauge_fredholm w hb x)
    (aug_fredholm hb hi hf hr.contDiff hu x)

/-- Paired ellipticity criterion. -/
theorem joint_elliptic (hb : b.ModelsLinearization) (hc : c.ModelsLinearization)
    (hi : i.IsEquivariantProblem) (hj : j.IsEquivariantProblem)
    (h : Joint b c u u') (s : q.TraceSpace →L[ℝ] u'.Space) (hs : LeftInverse s u'.traceMap) :
    i.Elliptic u ∧ (i.prod j).Elliptic (u.prod u') :=
  ⟨hb.elliptic hi (h.left s hs),
    (hb.prod hc hi hj).elliptic (hi.prod hj) h.fredholm⟩

end LinearizedModel
end Yamabe.TorusCap.Boundary.BoundaryProblem

end

end

end OAI
