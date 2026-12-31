module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Mill

/-!
# Setup for pricing a marker

`Request`: the reading (at the level of a single finite label).
`Chamber`: add fresh digits (register OKMod) and a generic exact
sensor for the difference. We will always be able to do this
once R is sufficiently large absolutely.

No assumption that the anchor place is one of the targets. All
local hypotheses apply at the anchor **and** at each target.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT Lab _root_.NumberField ArithmeticIntersections Real

namespace Mill

variable (M : Mill)

/-- For sun testing we have the geometry at the original
anchor (not the zoom), besides the targets. -/
abbrev jet : (i : Option M.ι) → Jets (M.D.W.loc (M.site i)) (M.site i).p
  | none => M.base
  | some i => M.target i

lemma site_mem (i) : M.site i ∈ M.s := by cases i; exact M.ha; exact M.hv _

abbrev input (i) := M.D.input (M.site i) (M.site_mem i)
abbrev localBank (i) := makeBank (M.input i)

lemma physical (i) : Jets.Physical (makeOptic (M.input i)) (M.jet i) := by
  cases i
  · exact M.law_base
  · exact M.law_target _

/-- Specialize, then cool a generic state. -/
abbrev beam {X : L} (x : State M.D.W.gen X) : M.net.GoalState X :=
  M.Z.cool (M.D.W.sun M.a x)

end Mill

structure Request where
  M : Mill
  K : GField
  f : K →+* M.P
  g : K.G
  a : ℝ
  b : ℝ
  ab : a < b
  mode : b-a ≤ 1/2 ∨ (K.d = 1 ∧ ∃ k : ℕ, b-a = k * M.net.web.L)
  X : L
  x : X → 𝓞 K
  w : ℝ
  hw : 0 ≤ w
  fits : Fits x w

namespace Request

variable (R : Request)

abbrev u := R.b - R.a
abbrev J := Band.one R.g R.a R.b
abbrev desk := R.M.desk R.K R.f
abbrev echo (t) := R.desk.box R.J 1 t
abbrev zEcho (t) := R.echo t none

/-- Price criterion. -/
def Fair : Prop :=
  ∀ (h : ℝ), 0 ≤ h →
    ∀ (y : R.M.net.Candidates R.X) (z : R.M.net.GoalState R.X),
      (∀ i, LowAll (y i) 0) →
      (∀ i, (R.echo h (some i)).Reads (y i) R.x) →
      LowAll z 0 → Strengthens z (R.M.net.send y) →
      ∃ z', Strengthens z' z ∧ (R.zEcho h).Reads z' R.x ∧
        cost R.M.δ z' ≤ cost R.M.δ z + toll R.M.net.web R.K R.a R.b h R.w

/-- Budgeted log house. -/
abbrev size := R.w + 100 * (log R.M.R + log (rootDiscr R.K) + R.u)
abbrev height := (R.size + 10^7*log (4/min 1 R.u))*(exp R.b - exp R.a)

/-- New register of CRT digits. -/
abbrev F (n) := labOf (OKMod R.K n)
abbrev Y (n) := R.X.prod (R.F n).lab
abbrev digit (n) := (OKMod.mk R.K n).toAddMonoidHom
abbrev pick (n) : R.X → R.F n := R.digit n ∘ R.x

/-- At each original geometry. -/
abbrev σ (i) := (R.M.emb (R.M.site i)).comp R.f
abbrev slots (i) := (R.M.jet i).slots R.K (R.σ i)
abbrev window (i) (a b t) := (R.slots i).box (.one R.g a b) Set.univ 1 t
abbrev lEcho (i) (t) := R.window i R.a R.b t

lemma geo (i) : Slots.Geometry (R.slots i) (R.σ i) :=
  ((R.M.physical i).active R.K (R.σ i)).toGeometry

lemma zGeo : Slots.Geometry (R.desk.s none) (R.σ none) :=
  (R.M.law_zoom.active R.K _).toGeometry

abbrev diff {n} (r : R.F n → 𝓞 R.K) : R.Y n → 𝓞 R.K :=
  fun y => r y.2 - R.x y.1

abbrev obs {n} (r : R.F n → 𝓞 R.K) (y : R.Y n) : R.M.P :=
  R.f (R.g (R.diff r y))

end Request

structure Chamber (R : Request) where
  n : ℕ+
  rep : R.F n → 𝓞 R.K
  dig : Function.RightInverse rep (R.digit n)
  rich (i : Option R.M.ι) :
    ∃ k : ℕ, R.u ≤ k * log ((R.M.site i).p:ℕ) ∧ (((R.M.site i).p:ℕ)^k ∣ (n:ℕ))
  fresh (i : Option R.M.ι) :
    ∃ q, ((R.M.site i).p : ℕ) ≤ q ∧
      ResSlot q (R.M.emb (R.M.site i) ∘ R.obs rep)
  q : ℕ
  wide : R.u ≤ log q
  disk : SunDisk R.M.D R.M.emb (R.Y n) (R.obs rep) q R.size

namespace Chamber

variable {R : Request} (C : Chamber R)

abbrev F := R.F C.n
abbrev Y := R.Y C.n
abbrev ψ := R.diff C.rep
abbrev pick := R.pick C.n
abbrev digit := R.digit C.n

lemma digit_diff (y) : C.digit (C.ψ y) = y.2 - C.pick y.1 :=
  (map_sub C.digit _ _).trans (congrArg₂ (· - ·) (C.dig y.2) rfl)

/-- Generic sensor. -/
abbrev sensor := C.disk.val R.a R.b

abbrev ray (i) (a b t) :=
  R.M.D.W.sun (R.M.site i) (dilate t (C.disk.val a b))
abbrev sun (i) (t) := C.ray i R.a R.b t
abbrev cool (t) := R.M.beam (dilate t C.sensor)

/-- Zoom emitter realizing marker echo at the CRT modulus. -/
abbrev target (t) := (R.zEcho t).view C.digit

end Chamber

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
