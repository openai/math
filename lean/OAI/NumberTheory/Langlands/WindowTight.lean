module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactArc
public import OAI.NumberTheory.Langlands.RawPP.PPOps
public import OAI.NumberTheory.Langlands.Profile.Cell
public import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Jet slots in tight coordinates

Using a travel prime q away from the place of interest, we represent
each slot on the tape wire of the tight width.
Projection, restriction, and a p-radix action (endomorphisms of each
slot) are **cut graphs**. Positive exponent s of p means increment in width
is s (not multiplied by log p). These graphs remain true graphs on
specialization to windows or residue away from q.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

def Profile.tightWidth {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (f : Profile G) : NNReal := ⟨_, f.mass_nonneg⟩

namespace FundamentalCurve

/-- Graph between whole wires. -/
def IsArrow {C : Ac} (S : RawPP C) {X Y} (R : S.pred (bip X Y)) : Prop :=
  S.dom R = ⊤ ∧ S.mulVal R = ⊥

open ArithmeticIntersections
open scoped Ac

namespace Tower.Level.IsTape

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
variable (q : Nat.Primes)

/-- Slot wire. -/
abbrev tight (f : Profile L.K) : B.R.N := hl.wire f.tightWidth

/-- Projection of a fitting wire onto a slot. -/
def proj (w : NNReal) (f : Profile L.K) :
    L.unary.pred (bip (hl.wire w) (hl.tight f)) :=
  L.unary.pre (bip.desc (aid _) (-(hl.rad q f.tightWidth w))) (hl.kernel w f)

/-- Restriction. -/
abbrev rest (f g : Profile L.K) : L.unary.pred (bip (hl.tight f) (hl.tight g)) :=
  hl.proj q f.tightWidth g

/-- Radix action. -/
def endom (p : Nat.Primes) (f : Profile L.K) (s : ℝ) :
    L.unary.pred (bip (hl.tight f) (hl.tight f)) :=
  L.unary.seq (L.unary.graph (hl.rad p f.tightWidth (f.tightWidth + s.toNNReal)))
    (hl.proj q _ f)

/-- Cylinder on kernel. -/
abbrev den (w : NNReal) (f : Profile L.K) (X) := L.unary.ten.lcyl X (hl.kernel w f)

/-- Condition on a cut for generation. -/
def _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CanGenerate (L : T.Level)
    {X} (x : L.unary.pred X) (k : ℝ) : Prop :=
  (B.R.ofN X).Rational (L.D.sub.incl x) ∧
    Jet.SlopeLower (B.R.ofN X) (L.D.sub.incl x) k

/-- Formulas for a specialization, including identity.

Rest composes (`proj_rest` with tight w); its section is a q-radix
via `proj_cancel`.
That rest carries jets can be read off from
`proj_def`, `pre_jet`, `restrict_jet`: on a pair x,y related
by rest from f to g, the q-radix of y agrees with x modulo the
g-kernel. The preimage of jet(g) equals jet(f) plus this kernel.
Likewise endom carries jets by `proj_endom` and `carry_jet`.
-/
structure Projected (P : RawPP B.R.N)
    (sp : ∀ {X}, L.unary.pred X → P.pred X) : Prop where
  proj_def {w : NNReal} {f : Profile L.K} (hw : f.mass ≤ w) :
    sp (hl.proj q w f) =
      P.pre (bip.desc (aid _) (-(hl.rad q f.tightWidth w))) (sp (hl.kernel w f))
  proj_arrow {w : NNReal} {f : Profile L.K} (hw : f.mass ≤ w) :
    IsArrow P (sp (hl.proj q w f))
  proj_cancel {w : NNReal} {f : Profile L.K} (hw : f.mass ≤ w) :
    P.seq (P.graph (hl.rad q f.tightWidth w)) (sp (hl.proj q w f)) = P.graph (aid _)
  proj_travel {w u : NNReal} {f : Profile L.K} (hw : f.mass ≤ w) (hu : w ≤ u) :
    P.seq (P.graph (hl.rad q w u)) (sp (hl.proj q u f)) = sp (hl.proj q w f)
  proj_rest {w : NNReal} {f g : Profile L.K} (hw : f.mass ≤ w) (hg : g ≤ f) :
    P.seq (sp (hl.proj q w f)) (sp (hl.rest q f g)) = sp (hl.proj q w g)
  endom_arrow {p} (hp : p ∈ t.uses) (f) {s} (hs : 0 ≤ s) :
    IsArrow P (sp (hl.endom q p f s))
  proj_endom {p} (hp : p ∈ t.uses) {w u : NNReal} {f : Profile L.K}
      (hw : f.mass ≤ w) {s} (hs : 0 ≤ s) (hu : (u:ℝ) = w + s) :
    P.seq (sp (hl.proj q w f)) (sp (hl.endom q p f s)) =
      P.seq (P.graph (hl.rad p w u)) (sp (hl.proj q u f))
  generated {w : NNReal} {f : Profile L.K} (hw : f.mass ≤ w)
      {X} {x : L.unary.pred X} {k} (hx : L.CanGenerate x k) (hk : f.mass ≤ w + k) :
    sp (hl.jet w f x) = sp (hl.sections w x) ⊔ sp (hl.den w f X)
  restrict_jet {w : NNReal} {f g : Profile L.K} (hw : f.mass ≤ w) (hg : g ≤ f)
      {X} (x : L.unary.pred X) :
    sp (hl.jet w f x) ⊔ sp (hl.den w g X) = sp (hl.jet w g x)
  pre_jet {w u : NNReal} {f : Profile L.K} (hw : f.mass ≤ w) (hu : w ≤ u)
      {X} (x : L.unary.pred X) :
    P.pre (X ◁ₐ hl.rad q w u) (sp (hl.jet u f x)) = sp (hl.jet w f x)
  carry_jet {p} (hp : p ∈ t.uses) {w u : NNReal} {f : Profile L.K}
      (hw : f.mass ≤ w) (hu : w ≤ u) {X} (x : L.unary.pred X) :
    P.map (X ◁ₐ hl.rad p w u) (sp (hl.jet w f x)) ≤ sp (hl.jet u f x)

/-- Sharp bounds at p. -/
structure EndomDepth (p : Nat.Primes) (P : WinRead L.unary) : Prop where
  lower (A : Box r) {f} (hf : f ≤ A.profile) {s} (hs : 0 ≤ s) :
    P.ran (P.sp (hl.endom q p f s)) ≤ P.mark (A.lowerDepth p s) (hl.tight f)
  upper (A : Box r) {f} (hf : f ≤ A.profile) {s} (hs : 0 ≤ s) :
    P.mark (A.upperDepth p s) (hl.tight f) ≤ P.ran (P.sp (hl.endom q p f s))

open _root_.MeasureTheory

/-- Prime-sector hypothesis at χ. The fiber of the cell has value zero
or the period almost everywhere. -/
def _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Whole (L : T.Level)
    (χ : L.CompactPt) (p : Nat.Primes) (C : Profile.Cell L.K) : Prop :=
  ∀ᵐ y ∂(L.compactLaw (some p)),
    (C.layer 1).fiber χ y = 0 ∨ (C.layer 1).fiber χ y = logPrime p

/-- On a sector slot the residue endomorphism shifts. -/
structure Origin (χ : L.CompactPt) (p : Nat.Primes) (C : Profile.Cell L.K) : Prop where
  ran {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    L.unary.ran (χ.residue (hl.endom q p (C.layer (a+b)) (logPrime p*b))) =
      L.unary.ker (χ.residue (hl.rest q (C.layer (a+b)) (C.layer b)))
  ker {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    L.unary.ker (χ.residue (hl.endom q p (C.layer (a+b)) (logPrime p*b))) =
      L.unary.ker (χ.residue (hl.rest q (C.layer (a+b)) (C.layer a)))

structure TightLaws [RankQuotients.{0}] : Prop where
  generic {q : Nat.Primes} (hq : q ∈ t.uses) : hl.Projected q L.unary.toRawPP (fun x => x)
  residue {q : Nat.Primes} (hq : q ∈ t.uses) (χ : L.CompactPt) (hne : some q ≠ χ.label) :
    hl.Projected q L.unary.toRawPP χ.residue
  eval {q : Nat.Primes} (hq : q ∈ t.uses) {v} (hne : some q ≠ v) (e d) :
    hl.Projected q (L.evalRead v e d).toRawPP (L.evalRead v e d).sp
  depth {q : Nat.Primes} (hq : q ∈ t.uses) {p} (hp : p ∈ t.uses) (hne : q ≠ p) (e d) :
    hl.EndomDepth q p (L.evalRead (some p) e d)
  origin {q : Nat.Primes} (hq : q ∈ t.uses) {p} (hp : p ∈ t.uses) (hne : q ≠ p)
      {χ : L.CompactPt} (hχ : χ.label = some p) {C} (hC : L.Whole χ p C) :
    hl.Origin q χ p C
  mass (f) : L.unary.mass (hl.tight f) = t.mult * f.mass
  act_kernel {w : NNReal} {f : Profile L.K} (hw : f.mass ≤ w) (z) :
    L.D.action.act z (hl.kernel w f) = hl.kernel w (f.right z)
  act_jet {w : NNReal} {f : Profile L.K} (hw : f.mass ≤ w) (z)
      {X} (x : L.unary.pred X) :
    L.D.action.act z (hl.jet w f x) = hl.jet w (f.right z) x
  dist_jet {w : NNReal} {f : Profile L.K} (hw : f.mass ≤ w) {X} (x y : L.unary.pred X) :
    dist (hl.jet w f x) (hl.jet w f y) ≤ t.mult * f.mass * dist x y
  dense (X) : Dense {x : L.unary.pred X | ∃ k, L.CanGenerate x k}

end Tower.Level.IsTape

class HaveTight : Prop extends HaveCompactArc where
  tightLaws {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {L : T.Level} {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l) :
    hl.TightLaws

namespace Tower.Level.IsTape
export HaveTight (tightLaws)
end Tower.Level.IsTape

end OAI.NumberTheory.Langlands.FundamentalCurve
