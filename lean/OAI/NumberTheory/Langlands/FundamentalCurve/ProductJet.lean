module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.Transport.ArcTransport

/-!
# Generic jets on products, at an axis

`A.vertical y` is an `Arc` in the product wire system;
its `.wCut` (or `A.jet y`) are the **generic** vertical jets.
`.gCut` is the grade cut.

Dates: profiles. Use `NNReal` widths.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Filter TimeGroup
open scoped Ac Topology

/-- Constant-body grade cut: the capsule with filling `x`. -/
def Arc.capsule {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : NNReal → C} {Ω : Type}
    (j : Arc S T Ω) (w) (a b : Ω → ℝ) {X} (x : S.pred X) : S.pred (X ⊗ₒ T w) :=
  (S.ten.cyl (T w) x ⊓ j.den w a X) ⊔ j.den w b X

namespace Tower

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {J : Type} [Finite J]

/-- All lower slopes at least `k` in this axis. -/
def SlopeLower (T : Tower B) (y : J) {X} (x : (T.prod J).pred X) (k : ℝ) : Prop :=
  ∀ p ≤ x, T.d y p + ((k * (rk x - rk p) : ℝ) : EReal) ≤ T.d y x

namespace Atlas

variable (A : T.Atlas) [A.Valid]

abbrev tapeWire (w : NNReal) : B.R.N :=
  A.wire w.property

/-- Common properties needed in both generic vertical and diagonal
arcs. Width `w` (or `u`), profile/date `f`, input cut `x`. -/
structure JetArc (y i : J) (j : Arc (T.prod J) A.tapeWire T.Z) : Prop where
  mult : j.mult = A.tape.mult
  kernel (w : NNReal) (f : Profile T.K) :
    j.kernel w f = A.kernel i w.property f
  ready {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w) :
    j.Ready (kappa T.K) w f
  transport {w u : NNReal} {f : Profile T.K} (hf : f.mass ≤ w)
      (hu : w ≤ u) (p) :
    j.Transport (A.rad p w.property u.property) f
  clear {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w)
      {X} {x : (T.prod J).pred X} (hx : (T.const y).mem x) :
    j.wCut w f x = (T.prod J).ten.cyl (A.tapeWire w) x ⊔ j.den w f X
  sections_le {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w)
      {X} (x : (T.prod J).pred X) :
    A.sections y w.property x ≤ j.wCut w f x
  generated {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w)
      {X} {x : (T.prod J).pred X} {k} (hx : T.SlopeLower y x k) (hw : f.mass ≤ w + k) :
    j.wCut w f x = A.sections y w.property x ⊔ j.den w f X
  exhaust (f : Profile T.K) {X} {x : (T.prod J).pred X} (hx : T.d y x ≠ ⊥) :
    Tendsto (fun u => dist (j.wCut u f x) (A.sections y u.property x ⊔ j.den u f X))
      atTop (𝓝 0)

/-- Vertical (`y = i`) or diagonal (`i ≠ y`) arc. Determined at fitting widths
by `JetArc`, in particular generation and transport on dense inputs. -/
def arc (y i : J) : Arc (T.prod J) A.tapeWire T.Z :=
  have : Nonempty (Arc (T.prod J) A.tapeWire T.Z) :=
    ⟨⟨0, fun _ _ => ⊥, fun _ _ _ => ⊥⟩⟩
  Classical.epsilon (A.JetArc y i)

/-- Vertical generic arc. -/
abbrev vertical (y : J) := A.arc y y

/-- Vertical generic jet. -/
abbrev jet (y : J) (w : NNReal) (f : Profile T.K) {X} (x : (T.prod J).pred X) :=
  (A.vertical y).wCut w f x

/-- A vertical generic arc is also PP exact on inputs. -/
structure JetExact (j : Arc (T.prod J) A.tapeWire T.Z)
    (w : NNReal) (a b : Profile T.K) : Prop where
  inf {X} (x y : (T.prod J).pred X) :
    j.gCut w a b (x ⊓ y) = j.gCut w a b x ⊓ j.gCut w a b y
  sup {X} (x y : (T.prod J).pred X) :
    j.gCut w a b (x ⊔ y) = j.gCut w a b x ⊔ j.gCut w a b y
  map {X Y} (u : Mor X Y) (x) :
    j.gCut w a b ((T.prod J).map u x) =
      (T.prod J).map (u ▷ₐ A.tapeWire w) (j.gCut w a b x) ⊔ j.den w b Y
  pre {X Y} (u : Mor X Y) (x) :
    j.gCut w a b ((T.prod J).pre u x) =
      (T.prod J).pre (u ▷ₐ A.tapeWire w) (j.gCut w a b x) ⊓ j.den w a X

structure VerticalLaws (y : J) : Prop extends A.JetArc y y (A.vertical y) where
  exact {w : NNReal} {a b : Profile T.K} (hab : a ≤ b) (hb : b.mass ≤ w) :
    A.JetExact (A.vertical y) w a b
  act_y {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w)
      {X} (x : (T.prod J).pred X) (z) :
    T.actAt y z (A.jet y w f x) = A.jet y w (f.right z) x
  act {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w)
      {X} (x : (T.prod J).pred X) {v : J → T.Z} (hv : v y = 1) :
    T.act v (A.jet y w f x) = A.jet y w f (T.act v x)
  reindex {J' : Type} [Finite J'] (g : J ↪ J')
      {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w)
      {X} (x : (T.prod J).pred X) :
    A.jet (g y) w f (T.reindex g x) = T.reindex g (A.jet y w f x)
  thin {X} (x : (T.prod J).pred X) (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ {w : NNReal} {a b : Profile T.K},
      a ≤ b → b.mass ≤ w → (∀ z, (b-a) z ≤ c) →
      ∀ (x' : (T.prod J).pred X) (r : ℝ),
        (∀ z, (b-a) z ≠ 0 → dist (T.actAt y z x) x' ≤ r) →
        dist ((A.vertical y).gCut w a b x) ((A.vertical y).capsule w a b x') ≤
          A.tape.mult * (b-a).mass * (ε + r)

end Atlas

/-- Approximation by bounded-lower-slope inputs, preserving order and invariance. -/
def CanSmooth (T : Tower B) (y : J) (X : B.R.N) : Prop :=
  ∃ p : ℕ → (T.prod J).pred X → (T.prod J).pred X,
    (∀ x, Tendsto (fun n => p n x) atTop (𝓝 x)) ∧
    (∀ n, Monotone (p n)) ∧
    (∀ n x, T.SlopeLower y (p n x) (-(n : ℝ))) ∧
    ∀ n x (v : J → T.Z), scale (v y) = 1 →
      p n (T.act v x) = T.act v (p n x)

end Tower

class HaveVertical : Prop where
  verticalLaws {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J]
    (A : T.Atlas) [A.Valid] (y : J) :
    A.VerticalLaws y
  canSmooth {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J] (y : J) (X) :
    T.CanSmooth y X

namespace Tower
export HaveVertical (canSmooth)
namespace Atlas
export HaveVertical (verticalLaws)
end Atlas
end Tower

end OAI.NumberTheory.Langlands.FundamentalCurve
