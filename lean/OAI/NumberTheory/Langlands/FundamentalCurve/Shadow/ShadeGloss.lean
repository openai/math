module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowField
public import OAI.NumberTheory.Langlands.SerreLength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalEvalLength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.SpotTrace
import OAI.NumberTheory.Langlands.FundamentalCurve.Point.PointArrow
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic

/-!
# Dictionary bridges for the curve construction

These laws collect, for statement verification, identifications of
definitions with their intended readings.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

open ArithmeticIntersections Arith
open scoped Ac

@[expose] public section

section
variable {R : Arith} {v : R.Place}

/-- Window reduction, modulo length zero. We allow any choice of Serre quotient. -/
noncomputable def reduce (e : v.Eval) (Q : e.length.serre.Quo) (a b : ℝ) : AF R.C Q.cat :=
  (v.torsSub.lift (v.reduce a b) (v.isLocal_reduce a b)).seq Q.F

end

structure GlossWindow (R : Arith) : Prop where
  exists_quo {v : R.Place} (e : v.Eval) : Nonempty e.length.serre.Quo
  window {v : R.Place} (e : v.Eval) (Q : e.length.serre.Quo) (A D : R.Bundle)
      (f : Mor A.gen D.gen) (rat : A.Rat D f) :
    e.Strict A D f ↔
      ∀ a b, a < b → ((reduce e Q a b).map (A.src D f)).IsIso
  /-- Length interpretation: g is then the induced map. -/
  window_image {v : R.Place} (e : v.Eval) (Q : e.length.serre.Quo) {a b}
      {A D : R.Bundle} {f} (hab : a < b) (h : e.Strict A D f) :
    let F := reduce e Q a b
    ∃ g, F.map (A.src D f) ≫ₐ g = F.map (A.tgt D f) ∧
      (Q.length e.length (fun _ => id)).rk g = (b - a) * e.q A D f (b-a)
  point (P : PointFunctor R) {A D : R.Bundle} {f} (rat : A.Rat D f) :
    A.StrictAt D P.point f ↔ (P.F.map (A.src D f)).IsIso
  generic {A D : R.Bundle} {f} (rat : A.Rat D f) :
    A.StrictAt D (Point.generic R) f

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

structure GlossWire (L : T.Level) : Prop where
  /-- Generic arrow of wires is rational exactly when graph is a code. -/
  code {X Y : B.R.NG} (f : Mor X Y) :
    L.wires.score.rat f ↔
      (B.R.ofNG X).Rat (B.R.ofNG Y) (B.R.ng.map f) ∧
      L.D.sub.mem (X := bip X Y) (B.R.ng.map f).graph
  height {X Y : B.R.NG} (f : Mor X Y) (rat : L.wires.score.rat f) :
    L.wires.score.height f =
      - B.R.deg ((B.R.ofNG X).graph (B.R.ofNG Y) (B.R.ng.map f)).obj
  /-- tan is the clear tangent answer: an integral horizontal map specializing to
  the tangent morphism for every point functor at this point. -/
  tangent {X Y : B.R.NG} (f : Mor (L.wire X).gen (L.wire Y).gen)
      (p : L.Pt) (h : (L.wire X).StrictAt (L.wire Y) p f) :
    ∃ i, L.wires.score.tan p (L.liftArrow f) =
        L.liftArrow ((L.wire X).map (L.wire Y) i) ∧
      ∀ P : PointFunctor L.H, P.point = p.toPoint →
        P.F.map ((L.wire X).src (L.wire Y) f) ≫ₐ P.F.map i =
          P.F.map ((L.wire X).tgt (L.wire Y) f)
  fixed (a : B.k) (X : B.R.NG) (z : L.Z) :
    L.wires.score.tr z (L.wires.scalar a X) = L.wires.scalar a X

/-- Side conditions for statements, supplementing HaveLevelScores. -/
structure Gloss : Prop where
  field (B : Base) [B.Valid] : CharZero B.k ∧ Uncountable B.k ∧ IsAlgClosed B.k
  window (R : Arith) : GlossWindow R
  wire {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) : GlossWire L

end

namespace Gloss

variable {R : Arith} {A D : R.Bundle} {f : Mor A.gen D.gen}

private theorem source (w : Watch R) (h : A.Rat D f) :
    A.StrictAt D w.read f ↔ (w.F.map (A.src D f)).IsIso :=
  ⟨w.src_iso, fun m => (w.strictAt_iff_epic h).mpr m.epic⟩

variable [TraceKit R] {v : R.Place}

private noncomputable def watch (e : v.Eval) (Q : e.length.serre.Quo) (a b : ℝ) :
    Watch R where
  D := Q.cat
  measured := ⟨Q.length e.length (fun _ => id), Q.length_faithful _ _ (fun _ => id)⟩
  F := reduce e Q a b
  scale := max (b-a) 0
  rank_bundle X _ := by
    change e.len (v.reduce a b X) = _
    rw [TraceKit.len_reduce,mul_comm]
    exact TraceKit.trace_bundle e (Bundle.of X) _
  rightExact := by
    apply AF.RightExact.seq _ Q.exact.rightExact
    exact v.reduce_rightExact a b

private theorem read (e : v.Eval) (Q : e.length.serre.Quo) (a b : ℝ) :
    (watch e Q a b).read = e.atTrace (b-a) :=
  funext (TraceKit.len_reduce e a b)

theorem window_aux [Serre.Available.{0}] : GlossWindow R where
  exists_quo _ := Serre.Available.exists_quo _ _
  point P {_ _ _} r := source P.watch r
  generic := Point.strict_generic
  window e Q A D f rat := by
    rw [e.strict_iff_trace]
    constructor
    · intro h a b hab
      have hs := h _ (sub_pos.mpr hab)
      rw [← read e Q] at hs
      exact (source _ rat).mp hs
    · intro h t ht
      have s := (source (watch e Q 0 t) rat).mpr (h 0 t ht)
      rwa [read, sub_zero] at s
  window_image {_} e Q {a b A D f} hab h := by
    have hs := h.strictAt_trace (b-a)
    rw [← read e Q] at hs
    let w := watch e Q a b
    refine ⟨_, w.src_sp hs, (w.rank_sp hs).trans ?_⟩
    dsimp [w]
    rw [read,e.obsRank_trace _ _ _ (sub_nonneg.mpr hab.le)]


omit [TraceKit R] in
private theorem follows (w : Watch R) (h : A.StrictAt D w.read f)
    (i : Mor A.obj D.obj) (z : A.obsRank D w.read (A.map D i - f) = 0) :
    w.F.map (A.src D f) ≫ₐ w.F.map i = w.F.map (A.tgt D f) := by
  have hi := w.regular.strictAt (A.integral_map D i)
  rw [sub_eq_add_neg, ← w.rank_sp (hi.add w.regular h.neg), (len_faithful _).rk_eq_zero,
    w.sp_add hi h.neg, w.sp_neg h, w.sp_map, ← sub_eq_add_neg, sub_eq_zero] at z
  rw [z,w.src_sp h]

variable [ResolutionAPI false] {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] (L : T.Level)

theorem wire_aux [L.CoreScores] : GlossWire L where
  code f := L.wireRat_iff f
  height f rat := by
    have h := ((L.wireRat_iff f).mp rat).1
    exact congrArg Neg.neg (B.R.deg_iso h.domainIso.symm)
  fixed a X z := L.wires.score.tr_clear z (L.wires.clear_scalar a X)
  tangent {X Y} f p h := by
    let A := L.wire X; let D := L.wire Y
    let i : Mor A.obj D.obj := p.toPoint.tan A D f
    have e : L.wires.score.tan p (L.liftArrow f) =
        L.liftArrow (A.map D i) := by
      change L.arrowTan .. = _
      rw [Tower.Level.arrowTan, L.down_liftArrow]
    refine ⟨i,e,fun P hp => follows P.watch ?_ i ?_⟩
    · show A.StrictAt D P.point f
      exact hp.symm ▸ (show A.StrictAt D p.toPoint f from h)
    · have m := A.integral_map D i
      have t := (L.strictAt_liftArrow f p).mpr h
      have c := (L.clear_liftArrow _).mpr m
      show A.obsRank D P.point _ = _
      rw [hp, ← L.q0_liftArrow (m.rat.sub h.rat), L.liftArrow_sub,
        ← L.wires.score.rank_tan ((c.strictAt p).sub t),
        L.wires.score.tan_sub (c.strictAt p) t, e, L.wires.score.tan_clear p c, sub_self,
        L.wires.score.rank_zero]

public theorem valid [Serre.Available.{0}] [HaveLevelScores]
    [HaveScalarClosure] [HaveManyScalars] (trace : ∀ R : Arith, TraceKit R) : Gloss where
  field _ _ := ⟨inferInstance, inferInstance, inferInstance⟩
  window R := letI := trace R; window_aux
  wire L := wire_aux L

end Gloss

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
