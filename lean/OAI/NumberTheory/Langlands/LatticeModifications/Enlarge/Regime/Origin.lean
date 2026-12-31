module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime.Component
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichDefs
public import OAI.NumberTheory.Langlands.TFun.Coeff
public import OAI.NumberTheory.Langlands.Law.Port
public import OAI.NumberTheory.Langlands.MeasuredOp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedNeutrals
import OAI.NumberTheory.Langlands.OpExternal
import OAI.NumberTheory.Langlands.ChangeCoeff
import OAI.NumberTheory.Langlands.TFun.EquivBack
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Passive coefficient enlargement in the escaped regime (Paper IV)

Start with arithmetic `T` as supplied by a valid base (or from it by
scaling or passage to the based part). Suppose in addition it is a
trimmed limit of components as specified here, for a countably incomplete
ultrafilter. Then:

* Going from neutrals to the untrimmed generics gives externality
  (`EscapeAPI`, compare `CompassAPI.escaped`).
* This earns the credential for enlarging horizontal coefficients to
  those untrimmed generics (`Triangle.escape`).

Here a witness `T.Supports D` is available for any valid base via `RichAPI.good`
(and persists through `based` and `scale`).
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime

open ArithmeticIntersections Arith

/-- External realization with escaped coefficients
(the formal credential used in coefficient enlargement). -/
class EscapeAPI : Prop where
  wide {I : Type} {U : UFrame I} [U.CI] {R : I → Arith}
      {T L : Arith} [NeutralTensor T] {s : Map T L} {D}
      (src : T.Supports D)
      (ok : ∀ i, Component (R i))
      (l : ALim U R s) :
    (T.nGenT.seq s.gT).External

/-! ### Passive credential and changes of coefficients -/

section
variable {N M K A : Ac.{0}}
  [Tensor N] [Abel N] [Measured N]
  [Tensor M] [Abel M] [Measured M]
  [Tensor K] [Abel K] [Measured K]
  [Tensor A] [Abel A] [Measured A]

/-- Credential of interest: `f` is an exact length-preserving tensor functor,
and all passive coefficients in `K` have external realization over `N`. -/
structure Credential (i : TFun N M) (f : TFun M K) : Prop where
  scales : f.Scales 1
  external : (i.seq f).External

variable {i : TFun N M} {f : TFun M K}

namespace Credential

/-- A smaller enlargement, compared by `u`, qualifies too. -/
theorem restrict (h : Credential i f)
    {g : TFun M A} {u : TFun A K}
    (s : u.Scales 1) (t : AI (g.seq u).toAF f.toAF) : Credential i g where
  scales := AF.Scales.of_seq_one (h.scales.of_iso t.symm) s
  external := TFun.External.of_seq (h.external.iso (t.symm.pre i.toAF)) s

/-- Transport along an equivalence of the passive category.
E.g., to pass from the untrimmed generics to the literal rank step. -/
theorem lift (h : Credential i f)
    {u : TFun A K} (s : u.Scales 1) (k : u.IsEquiv) :
    ∃ g : TFun M A, Credential i g ∧ Nonempty (TI (g.seq u) f) := by
  let t : TI ((f.seq (u.inverse k)).seq u) f :=
    ((u.ε k).pre f).copyEnds (TFun.seq_assoc ..).symm (TFun.seq_id ..)
  exact ⟨_, h.restrict s t.toAI, ⟨t⟩⟩

/-- Turn around (for starting in emitter orientation).
Note the double opposite at `M`; we return to the original
abelian structure there. -/
theorem turn [Abel M.op] [Abel N.op] [Abel K.op]
    {j : TFun N M.op} {g : TFun M.op K}
    (h : Credential j g) :
    Credential (show TFun N.op M from j.op) (show TFun M K.op from g.op) where
  scales := by
    let : Abel M.op.op := (inferInstance : Abel M)
    exact AF.scales_op_iff.mpr h.scales
  external := by
    let : Abel N.op.op := (inferInstance : Abel N)
    let : Abel K.op.op := (inferInstance : Abel K)
    exact TFun.External.of_retro h.external

private theorem inverse_external {e : TFun A N} (k : e.IsEquiv) (s : e.Scales 1) :
    (e.inverse k).External :=
  ((TFun.external_id _).iso (e.ε k).symm.toAI).of_seq s

/-- Equivalence with scaling gives externality. -/
theorem equiv_external {e : TFun A N} (k : e.IsEquiv) (s : e.Scales 1) :
    e.External :=
  ((TFun.external_id _).iso (e.η k).toAI).of_seq
    (AF.Scales.of_seq_one ((AF.scales_id _).of_iso (e.ε k).symm.toAI) s)

variable [Law.PortCriterion] [TensorMeasured N] [TensorMeasured A]

/-- Remove an equivalence at the source of testing coefficients. -/
theorem cancel {e : TFun A N}
    (k : e.IsEquiv) (s : e.Scales 1) (h : Credential (e.seq i) f) :
    Credential i f where
  scales := h.scales
  external := ((inverse_external k s).seq h.external).iso
    ((e.ε k).post (i.seq f)).toAI

end Credential
end

/-! ### Triangle

We recognize the coefficients in the neutral-to-horizontal-to-generic
composite and track also passage to the based part or degree rescaling.
-/

section
variable {R : Arith} [NeutralTensor R]
variable {N M : Ac.{0}} [Tensor N] [Tensor M]
  [Abel N] [Measured N] [Abel M] [Measured M]

/-- `i` followed by `g` gives the neutral-to-generic functor, at the level
of underlying additive functors, up to a change of neutral model.
This tag suffices in `Triangle.escape`. -/
@[expose] def Triangle (R : Arith) [NeutralTensor R] (i : TFun N M) (g : TFun M R.G) :
    Prop :=
  g.Scales 1 ∧ ∃ e : TFun N R.N, e.Scales 1 ∧ e.IsEquiv ∧
    Nonempty (AI (i.seq g).toAF (e.toAF.seq R.nGen))

theorem Triangle.start {i : TFun R.N M} {g : TFun M R.G}
    (s : g.Scales 1) (t : TI (i.seq g) (R.nInclT.seq R.genT)) :
    Triangle R i g :=
  ⟨s, .id _, AF.scales_id _, AF.IsEquiv.id _, ⟨t.toAI⟩⟩

variable {i : TFun N M} {g : TFun M R.G}

/-- Also if we restrict the target of `g` to the based part. The restriction
exists since all objects in `M` are already generated by neutrals. -/
theorem Triangle.based (h : Triangle R i g) (d : i.SubquotDense) :
    ∃ m, Triangle R.based i (R.basedG.liftT g m) := by
  obtain ⟨s, e, se, eqv, ⟨t⟩⟩ := h
  have m (X) : R.basedG.mem (g X) := by
    obtain ⟨Y, _, _, _, mono, epi⟩ := d X
    exact ⟨e Y, _, _, _, (s.exact.map_monic mono).seq (t.app Y).hom_monic, s.exact.map_epic epi⟩
  refine ⟨m, ?_, e.seq R.baseNeutrals, se.seq_one R.baseNeutrals_scales,
    eqv.seq R.baseNeutrals_equiv, ⟨⟨fun X => R.basedG.liftIso (t.app X), t.natural⟩⟩⟩
  exact ⟨fun _ _ _ _ _ k =>
    ⟨(s.exact k).monic, (s.exact k).exact, (s.exact k).epic⟩, s.len_mul, zero_le_one⟩

/-- Also after degree rescaling; with the very same `g`. -/
theorem Triangle.scale (h : Triangle R i g) (c : {x : ℝ // 0 < x}) :
    Triangle (R.scale c) i g := by
  obtain ⟨s, e, se, eqv, t⟩ := h
  -- The neutral categories just re-identify (compare `baseNeutrals`).
  let n : TFun R.N (R.scale c).N := {
    obj X := ⟨_, ((R.ofN X).scale_neutral c).mpr X.2⟩
    map f := f
    map_add _ _ := rfl
    map_aid _ := rfl
    map_seq _ _ := rfl
    mul _ _ := .refl _
    unit := .refl _
    mul_nat f g := (TFun.id R.N).mul_nat f g
    assoc X Y Z := (TFun.id R.N).assoc X Y Z
    braid X Y := (TFun.id R.N).braid X Y
    lunit X := (TFun.id R.N).lunit X
    runit X := (TFun.id R.N).runit X
  }
  refine ⟨s, e.seq n, se.seq_one ?_, eqv.seq ?_, t⟩
  · exact ⟨fun _ _ _ _ _ k => ⟨k.monic, k.exact, k.epic⟩, fun _ => (one_mul _).symm, zero_le_one⟩
  · refine ⟨fun _ _ f => ⟨f, rfl⟩, fun _ _ _ _ k => k, fun Y => ?_⟩
    exact ⟨⟨_, (((R.scale c).ofN Y).unscale.scale_neutral c).mp Y.2⟩, ⟨IsoA.refl Y⟩⟩

end

/-! ### Enlargement -/

variable [EscapeAPI] [Law.PortCriterion]
variable {N M : Ac.{0}}
  [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
  [Tensor M] [Abel M] [Measured M]

/-- Enlarge to the untrimmed generics. Applies in either orientation. -/
theorem Triangle.escape {I : Type} {U : UFrame I} [U.CI] {R : I → Arith}
    {T L : Arith} [NeutralTensor T] {s : Map T L} {D}
    {i : TFun N M} {g : TFun M T.G}
    (h : Triangle T i g)
    (src : T.Supports D) (ok : ∀ i, Component (R i)) (l : ALim U R s) :
    Credential i (g.seq s.gT) where
  scales := h.1.seq_one (AF.scales_one_iff.mpr ⟨s.exactG, s.rank_eq⟩)
  external := by
    obtain ⟨_, e, se, eqv, ⟨t⟩⟩ := h
    exact ((Credential.equiv_external eqv se).seq (EscapeAPI.wide src ok l)).iso
      (t.symm.post s.g)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime
