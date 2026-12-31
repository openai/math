module

public import OAI.NumberTheory.Langlands.DiffusePencil
public import OAI.NumberTheory.Langlands.ED.Splitting
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AlignUnary
public import OAI.NumberTheory.Langlands.StrictTransport
public import OAI.NumberTheory.Langlands.ED.Gauge.Spectator
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Core
public import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.Inclusion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Script

/-!
# Elliptic instruments (data of marks)
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal

open CategoryTheory.Langlands

@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X Y Z : L.Spool}
variable {d e : Type} [Fintype d] [Fintype e]
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal

abbrev Poses (L : T.Level) (n : ℕ) := Fin n → L.Z

def ratio (p : Poses L n) : ℝ := ∑ i, (p i).scale

structure Harness (d : Type) [Fintype d] (X : L.Spool) where
  family : Diagram d L.H.B
  gauge : Gauge family X.h

def Harness.seat (A : Harness d X) (Y : L.Spool) : Harness d (X.tensor Y) :=
  ⟨A.family.post (tRight Y.h.inB), A.gauge.spect _⟩

variable {Q : B.R.NG}

def Harness.move (A : Harness d (hard L Q)) (z : L.Z) : Harness d (hard L Q) :=
  let r := (L.D.translate false z).toBasedAddMap
  ⟨A.family.post r.bundleAF, A.gauge.push (X := show B.R.N from Q) r⟩

/-- The external product family, with product compression. -/
def Harness.Product (A : Harness d X) (A' : Harness e Y)
    (D : Harness (d ⊕ e) (X.tensor Y)) : Prop :=
  ∃ z : Splitting (tensorBi _) Set.univ Set.univ A.family A'.family D.family,
    ∀ W V, D.gauge.e (Width.sum W V) =
      (L.H.gen.iso (z.iso trivial trivial)).trans ((A.gauge.e W).tensor (A'.gauge.e V))

/-- Family at a Lie level, with neutral amplification allowed. -/
def Leveled (A : Diagram d L.H.B) : Prop :=
  ∃ (q : LieQuotient T.K)
    (m : BasedMap ((lie q).horiz false).F (L.horiz false).F)
    (A₀ : Diagram d (lie q).H.B) (Z : B.R.NG),
    lie q ≤ L ∧
    (lie q).D.sub.IsInclusion L.D.sub m ∧
    (lie q).hScalar.Horizontal A₀ ∧ 0 < (L.wire Z).rank ∧
    A = (A₀.post m.bundleAF).post (tRight (L.wire Z).inB)

/-- A posed family and trivializations. -/
structure Instrument (n : ℕ) (d : Type) [Fintype d] (X : L.Spool) where
  C : CommAlgCat.{0} B.k
  frame : Framed B.k d C
  act : Poses L n → C →ₐ[B.k] X.End
  atPose : Poses L n → Harness d X

namespace Instrument

variable (a : Instrument n d X) (b : Instrument n e Y)

structure Good : Prop where
  pos : X.Pos
  horizontal p : L.hScalar.Horizontal (a.atPose p).family
  reads p : (a.atPose p).gauge.Reads a.frame (fun x => KEnd.hom (a.act p x))
  bounded : ∃ M : ℝ, ∀ p, edist ((a.atPose p).gauge.lat 0) X.h.form ≤
    ENNReal.ofReal (M * ratio p)

structure Pads (c : Instrument n d (X.tensor Z)) (f : a.C →ₐ[B.k] c.C) : Prop where
  pos : Z.Pos
  frame : c.frame = a.frame.map f
  act p x : c.act p (f x) = X.wr Z (a.act p x)
  harness p : c.atPose p = (a.atPose p).seat Z

structure Mix (c : Instrument n (d ⊕ e) (X.tensor Y))
    (f : a.C →ₐ[B.k] c.C) (g : b.C →ₐ[B.k] c.C) : Prop where
  frame : c.frame.Splits (a.frame.map f) (b.frame.map g)
  act₁ p x : c.act p (f x) = X.wr Y (a.act p x)
  act₂ p x : c.act p (g x) = X.wl Y (b.act p x)
  harness p : (a.atPose p).Product (b.atPose p) (c.atPose p)

structure Solo (a : Instrument n d (hard L Q)) (i : Fin n)
    (A : Harness d (hard L Q)) : Prop where
  horizontal : L.hScalar.Horizontal A.family
  leveled : Leveled A.family
  strict : A.gauge.Strict
  harness p : a.atPose p = A.move (p i)
  act {p q} : p i = q i → a.act p = a.act q

end Instrument

structure Annex (L : T.Level) where
  E : Type
  [normed : NormedAddCommGroup E]
  [ips : InnerProductSpace ℝ E]
  embed : L.height →ₗᵢ[ℝ] E

attribute [instance] Annex.normed Annex.ips

/-- Mark vectors on the legs, given linearly on rational rows. -/
abbrev Accent (w : Annex L) (n : ℕ) (d : Type) :=
  (d → ℚ) →+ Legs n w.E

variable {w : Annex L}

structure Pitch (A : Diagram d L.H.B) (i : Fin n) (α : Accent w n d) : Prop where
  support (x) {j} : j ≠ i → α x j = 0
  agrees (x v) : dist (α x i) (w.embed v) ^ 2 = L.rowDefect A (rationalRow x) v

/-- Instrument made up of single-position families, with mark vectors attested. -/
inductive Plays (w : Annex L) {n : ℕ} :
    {d : Type} → [Fintype d] → {X : L.Spool} →
    Instrument n d X → Set (Fin n) → Accent w n d → Prop
| solo {d : Type} [Fintype d] {Q : B.R.NG} {a : Instrument n d (hard L Q)} {i A α} :
  a.Good → a.Solo i A → Pitch A.family i α → Plays w a {i} α
| pads {d : Type} [Fintype d] {X Z : L.Spool} {a : Instrument n d X}
    {c : Instrument n d (X.tensor Z)} {I α f} :
  Plays w a I α → c.Good → a.Pads c f → Plays w c I α
| mix {d e : Type} [Fintype d] [Fintype e] {X Y : L.Spool}
    {a : Instrument n d X} {b : Instrument n e Y}
    {c : Instrument n (d ⊕ e) (X.tensor Y)} {I J α β} {γ : Accent w n (d ⊕ e)} {f g} :
  Plays w a I α → Plays w b J β → Disjoint I J →
  c.Good → a.Mix b c f g →
  (∀ x, γ x = α (x ∘ Sum.inl) + β (x ∘ Sum.inr)) →
  Plays w c (I ∪ J) γ

/-- Parameter added on its own spectator, thereafter allowing further padding. -/
inductive Tuned (w : Annex L) {n : ℕ} {d : Type} [Fintype d] :
    {X : L.Spool} → (c : Instrument n d X) → Accent w n d → c.C → Prop
| fresh {X Z : L.Spool} {a : Instrument n d X} {c : Instrument n d (X.tensor Z)}
    {I α f z} {t : Mor Z.h.inB Z.h.inB} :
  Plays w a I α → c.Good → a.Pads c f →
  Z.h.rank = 1 →
  t.Diffuse →
  (∀ p, KEnd.hom (c.act p z) = X.gen ◁ₐ L.H.gen.map t) →
  Trop.FreshParam f.toRingHom z →
  Tuned w c α z
| pads {X Z : L.Spool} {a : Instrument n d X} {c : Instrument n d (X.tensor Z)}
    {α f z} :
  Tuned w a α z → c.Good → a.Pads c f → Tuned w c α (f z)

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
