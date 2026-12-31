module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Surface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal.EvalLaws.DiagRecital
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointClearAPI

/-!
# Diagonal lengths and residue on a vertical scene (untwisted)

Part of the diagonal-length theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
open ArithmeticIntersections Arith TimeGroup Filter
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {L M : T.Level} {x : I} {y i : J}

namespace Scene
variable (S : Scene y L .bare)

/-- Scene hypotheses (provided by surface theorem). -/
structure Seen : Prop extends S.Good where
  realized : ∃ (e : T.Active y) (m : BasedMap S.F e.F) (d : e.Diagonal),
    e.Valid ∧ d.Good ∧ S.LitBy e m

/-- Length for a coherent object. -/
def diagLen (i : J) (z : T.Z) (s : ℝ) : S.R.C → ℝ :=
  Classical.epsilon (Recital S.F (max s 0) (fun u v => T.dGap y i z s (S.see u) (S.see v)))

/-- Point at residue. -/
def diagPoint (i : J) (z : T.Z) : Point S.R :=
  letI : Nonempty (Point S.R) := ⟨Point.generic _⟩
  Classical.epsilon fun p : Point S.R =>
    Recital S.F 1 (fun u v => T.rGap y i z (S.see u) (S.see v)) p

structure DiagLaws (hi : i ≠ y) : Prop where
  continuous (N) : Continuous fun p : T.Z × ℝ => S.diagLen i p.1 p.2 N
  lift {z z' : T.Z} (e : TimeGroup.map L.proj z = TimeGroup.map L.proj z') (s) :
    S.diagLen i z s = S.diagLen i z' s
  point_lift {z z' : T.Z} (e : TimeGroup.map L.proj z = TimeGroup.map L.proj z') :
    S.diagPoint i z = S.diagPoint i z'
  eval {e : T.Active y} [e.Valid] {d : e.Diagonal} [d.Good] {m : BasedMap S.F e.F}
      (hm : S.LitBy e m) {U : Profile.Cell T.K} {hU : 0 < U.size}
      (ζ : (d.box i hi U hU).Eval) (N) (s) :
    S.diagLen i (d.addr ζ) s N = ζ.trace (m.c N) s
  short (N) {K : Set T.Z} (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ K, |S.diagLen i z s N / s - S.diagPoint i z N| ≤ ε
  point_continuous (N) : Continuous fun z => S.diagPoint i z N
  /-- Includes identity on horizontals and the rank formula. -/
  residue (z) : Nonempty (UniversalSpec S.seat.i (S.diagPoint i z))
  cut (z) (q : UniversalSpec S.seat.i (S.diagPoint i z)) {X} {u : (S.bundle X).Cut}
      (hu : (S.bundle X).Rational u) :
    (q.F.map ((S.bundle X).sat u).incl).Monic ∧
    ∃ v,
      S.see (S.seat.cut v) = T.residue y i z (S.see u) ∧
      q.F.sub ((S.bundle X).sat u) = q.F.sub (S.seat.sub v)
  move {I : Type} [Finite I] {x : I} {M : T.Level}
      {U : Scene x M .bare} (hu : U.Seen) {hl : L ≤ M}
      {m : Move T y x} {f : BasedTMap S.F U.F} (hf : S.Tracks U hl le_rfl m f)
      (z) (s) (N) :
    U.diagLen (m.f i) ((m.shift y)⁻¹ * z * m.shift i) (m.factor * s) (f.c N) =
      m.factor * S.diagLen i z s N

end Scene

/-- Coherent part of diagonal-length theorem. -/
def SceneTheorem (T : Tower B) : Prop :=
  ∀ {J : Type} [Finite J] {y i : J} {L : T.Level} (hi : i ≠ y)
    (S : Scene y L .bare), S.Seen → S.DiagLaws hi

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
