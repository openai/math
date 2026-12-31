module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Motion
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Ticket
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Tube
public import OAI.NumberTheory.Langlands.Aim

/-!
# Shifting a tube to a fresh copy: API
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
open Pairing
variable {n : ℕ} {K : Kit B.k} {b : Bunch K.G.Z n} {J P : Type}
open ED Forms
variable [Division] [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable {X : L.Spool} {d : Type} [Fintype d]

@[expose] public section
variable (D : Desk L ι J K b P)

def lats (t : Tube ι d X) (S : Width d) (j : J) := t.lat (D.pick j) S

variable (m : Marking K b)

def Goal (t : Tube ι d X) (a : ED.Shape d) (z : K.T n) (δ : ℝ) : Prop :=
  ∀ f φ, D.Realizes X t.act f φ → Aim m (t.p.map φ) a z δ

/-- One-way transfer principle. Use one instance of this for unary,
or for mixed case on a pair of tubes. -/
def Transfers (s : Scalar L.H) (ℓ : L.H.TorsionLength) : Prop :=
  ∀ {X : L.Spool} {d : Type} [Fintype d] {t : Tube ι d X}
    {a z δ} {S T : Width d} {u p q r},
    t.Works D.back s → D.Goal m t a z δ →
    D.Near ℓ X (D.lats t 0) → D.Near ℓ X (D.lats t S) →
    shapeWidth a = T - S →
    D.Motion ℓ (D.lats t S) (D.lats t T) u p q r →
    ∀ η, δ + δ < η → D.Ticket m ℓ z p q δ (r + η)


abbrev spoolMeter (X : L.Spool) := X.h.meter L.scalarHom

/-- Step bound via realization. -/
def Rates : Prop :=
  ∀ {X : L.Spool} {d : Type} [Fintype d]
    (t : Tube ι d X), X.Pos → D.back.Paints X t.act →
    ∀ f a, D.Realizes X t.act f a → ∀ v, Represents K b (t.p.map a) v →
    ∀ j W x, (Reading.fixed (t.act (D.pick j))).beta (spoolMeter X).height
        (t.p.system W x).term ≤
      2 * ‖m.point (v x)‖ ^ 2 * D.weight j

structure Powered [AddCommMonoid P] [LE P] (s : Scalar L.H) (ℓ : L.H.TorsionLength) : Prop
    extends D.Ready where
  tariff : ℓ.Tariff
  regular {X : L.Spool} : X.Pos → (spoolMeter X).Regular
  carries {X : L.Spool} : X.Pos → (spoolMeter X).Carries (spoolMeter X).height
  weaving : Weaving D.back s
  rates : D.Rates m

end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
