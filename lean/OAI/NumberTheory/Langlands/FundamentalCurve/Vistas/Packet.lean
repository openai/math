module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Leaf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Law
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Input
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Placement

/-!
# Vistas on a spindle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

open Gram Spec Spindle FrameBridge ArithmeticIntersections Arith ED _root_.MeasureTheory Filter
open scoped Ac Analysis.Langlands.Frobenius _root_.Topology

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]

section

variable [Serre.Available.{0}]

def amberTrace (U : UFrame I) (R : Arith) [R.NeutralTensor] :
    Trace (Spindle.Clear U R) (Raw U R) where
  path := amber U R
  scales := ⟨amber_exact U R, (fun _ => (one_mul _).symm), zero_le_one⟩

def amberCut (X : Spindle.Clear U R) :
    RankHom (Sb X) (Sb (amber U R X)) :=
  (amberTrace U R).scales.rankHom X

def Cube.raw {A : Type} {d : ℕ} [NeZero d] {D : Data A} {B : Spindle.Clear U R}
    (g : Cube d D B) : Cube d D (amber U R B) where
  one := g.one.push (amberCut _)
  two := g.two.push (amberCut _)
  three := g.three.push (amberCut _)
  four := g.four.push (amberCut _)

end

variable [Division]

section

variable {G : Type} [Group G] [TopologicalSpace G] {q : TimeMode G} {d : ℕ} [NeZero d]
  {D : Data q.Mat} {S : Arith} {Q : S.B}

def mark (j : Fin d) (x : Unit → ℤ) : Fin d → ℤ := Pi.single j (x ())


variable {L : PrimePlaces R} {m : PrimeMotion L G}
  {P : I → R.N} {p : Passage U (fun _ => R) S}

section

variable {E : Ac} [Tensor E] [Abel E] [Measured E] [TensorMeasured E]
  {B C : E}
  (g : Cube d D B) (s : Scalar S) (T : Trace S.G E)
  (i : Mor C B) (b : T.Place Q C)
  (f : Frames d D) (F : Ref Q d) (c : T.Place (F.A 0) C)

/-- An observation at displacement t. The corner depends on the event e
(taken inside good) and the mark j. -/
def Shot (e : Set (D.W (Fin d))) (j : Fin d) (t : TimeGroup G)
    (A : FramedList Q Unit (Gram.BasisLabel d q.Mat)) : Prop :=
  ∃ (B' : E) (k : Mor B' B) (a : T.Place (A.A 0) B'),
    Paired g s T i b f F c e k f.Y A a (q.S t) (mark j)

/-- Fits for all marks on e. -/
structure Film
    (r : Bridge p (fun i => R.ofN (P i)) Q) (v : Place R)
    (e : Set (D.W (Fin d))) (W : Rod m P (Fin d) (Gram.BasisLabel d q.Mat)) : Prop where
  pin : ∃ a : ∀ j, Sight W r (W.pin v) j,
    (∀ j, Shot g s T i b f F c e j 1 (a j).a) ∧ (∀ j k, (a j).Same (a k))

  move (j) {z : I → TimeGroup G} {t} (h : Tendsto z U.f (𝓝 t))
      (hc : IsCompact (closure (Set.range z))) :
    ∃ a : Sight W r (W.move v z) j, Shot g s T i b f F c e j t a.a

end

variable [Serre.Available.{0}] [S.Coherent] {B C : Spindle.Clear U R}

/-- A window from the arithmetic families to the cube in a spindle.

The cube itself is clear. The comparisons of framed lists with the cube
are in the raw generic category. The cube good corner has a fixed
representative C upstairs; for other corners (slot events) the representative
in raw can be chosen separately each time.

The motion for visibility can be given separately from the renewal
PrimeMotion.
-/
structure Packet (g : Cube d D B) (s : Scalar S) (T : Trace S.G (Raw U R))
    (i : Mor C B) (b : T.Place Q (amber U R C)) (f : Frames d D)
    (r : Label (Q ⊗ₒ Q) (OrthoGroup d))
    (F : Ref Q d) (c : T.Place (F.A 0) (amber U R C))
    (u : Bridge p (fun i => R.ofN (P i)) Q)
    (a : R.wires.SubRightAct (TimeGroup G))
    (m : PrimeMotion L G) (v : Place R) : Prop where
  cube : g.Valid
  laws : Laws q.ρ d D
  valid : s.Valid
  frames : ValidFrames q.ρ f
  seen : Seen g.raw T ((amber U R).map i) b f r
  lift : ClearCutLift u r
  ref : Vistas.Partner g.raw s T ((amber U R).map i) b f F c F c

  double : ∃ F' c', Vistas.Partner g.raw s T ((amber U R).map i) b f F c F' c' ∧
    Vis T b f F c F' c'
      {x | Plain (X := C ⊗ₒ C) a x} {x | ClearCut (X := C ⊗ₒ C) x}
  films (e) : MeasurableSet e → e ⊆ f.good → 0 < D.law _ e →
    ∃ W : Rod m P _ _, Film g.raw s T ((amber U R).map i) b f F c u v e W

end


variable [Serre.Available.{0}]

class PacketAPI : Prop where
  input
    {I : Type} {U : UFrame I} {R S : Arith} [R.NeutralTensor]
    [LengthComplete (Raw U R)] [S.Full]
    {G : Type} [Group G] [TopologicalSpace G] {q : TimeMode G} {d : ℕ} [NeZero d]
    {D : Data q.Mat} {L : PrimePlaces R} {P : I → R.N}
    {p : Passage U (fun _ => R) S} {Q : S.B} {B C : Spindle.Clear U R}
    {g : Cube d D B} {s : Scalar S} {T : Trace S.G (Raw U R)}
    {i : Mor C B} {b : T.Place Q (amber U R C)} {f : Frames d D}
    {r : Label (Q ⊗ₒ Q) (OrthoGroup d)}
    {F : Ref Q d} {c : T.Place (F.A 0) (amber U R C)}
    {u : Bridge p (fun i => R.ofN (P i)) Q}
    {a : R.wires.SubRightAct (TimeGroup G)}
    {m : PrimeMotion L G} {v : Place R}
    (ha : Law U a)
    (hsplit : Edge r → SplitsLater r)
    (h : Packet g s T i b f r F c u a m v) :
    ∃ M : Model q (Fin d) (Gram.V d), FrameBridge.Input M s r F u m v

end OAI.NumberTheory.Langlands.FundamentalCurve.Vistas
