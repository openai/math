module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Facing
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Transfer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Shore
import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Law

/-!
# Unary desk specification
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
@[expose] public section

open ArithmeticIntersections ED Pairing Forms HeckeLFunctions Spool
open scoped InnerProductSpace

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] [Division] [Algebra K0 B.k]
variable [Points B.k] [Points.FramesAPI B.k]
variable {L : T.Level} [L.CoreScores] [L.Running]
variable {H : Harmonic L.ground.K} {m : Metering (L.groundKit H)}
local notation "K" => (L.groundKit H)
open Align Align.Desk
open scoped CompactlySupported
local notation "Prof" => C_c(L.ground.Pt, ℝ)
local notation "ord" => L.game.xOrders L.score

abbrev SoloDesk (L : T.Level) (H : Harmonic L.ground.K) :=
  Desk L Unit Unit (L.groundKit H) ((L.groundKit H).ord 1) C_c(L.ground.Pt, ℝ)

/-- Requirements of the unary desk at support `s`. -/
structure Solo (D : SoloDesk L H) (m : Metering K)
    (s : TopologicalSpace.Compacts L.ground.Pt) : Prop where
  back : D.back.Valid
  law : (ord).Law
  placed {X f} : X.Pos → f ∈ D.m.placed X → X.Placed f
  pose : D.pose () = 1
  weight : D.weight () = 1
  tariff : L.transverse.Tariff
  lower {X : L.Spool} {a : Op Unit X} {p q : Prof} :
    X.Pos → (ord).Fits s p → (ord).Fits s q → (∀ x ∈ s, p x < q x) →
    L.Trail X.h X.h q (KEnd.hom (a ())) → D.m.Lower a p
  transfers : D.Transfers (m.marking ((K).ord 1)) L.hScalar L.transverse
  issue {z p e δ b ε} :
    (ord).Fits s p → (ord).Fits s e →
    D.Ticket (m.marking ((K).ord 1)) L.transverse z (p-e) (-p-e) δ b →
    δ ≤ ε → b ≤ ε → L.XApprox H m s z p e ε

open Arith Arith.TorsionLength
open scoped Ac

section Generic
omit [SecondCountableTopology T.K] [Division] [Algebra K0 B.k] [Points B.k]
  [Points.FramesAPI B.k] [L.CoreScores] [L.Running]

def opUnit {X : L.Spool} {J : Type} (i : J → IsoA X.gen X.gen) :
    (Op J X)ˣ where
  val j := (i j).hom
  inv j := (i j).inv
  val_inv := funext fun j => (i j).inv_hom
  inv_val := funext fun j => (i j).hom_inv

end Generic

variable {s : TopologicalSpace.Compacts L.ground.Pt} {D : SoloDesk L H}
variable [Spot B.R] [L.WindowDepth]

/-- A trek gives motion in unary bills, with a little extra slack. -/
lemma Solo.motion (hs : Solo D m s)
    {p e e' : Prof} (hq : L.UnarySlack s p e e')
    {A C : L.H.Bundle} {X : L.Spool} {i j b}
    (h : L.Move A C p e b)
    (hi : A.StrictIso X.h i) (hj : C.StrictIso X.h j) :
    X.Pos ∧ D.Near L.transverse X (fun _ => A.form.reframe i) ∧
      ∃ u, D.Motion L.transverse (fun _ => A.form.reframe i)
        (fun _ => C.form.reframe j) u (p-e') (-p-e') b := by
  let := hs.law
  obtain ⟨c,k⟩ := close_of_strict hs.tariff hi
  obtain ⟨g,hg,kg,wg⟩ := h.relocate hs.tariff hi hj
  have hx : X.Pos := lt_of_lt_of_eq h.pos (L.H.rank_iso i)
  refine ⟨hx, ⟨c, fun | () => ?_⟩, opUnit (fun _ => g), ?_, ?_, fun | () => ?_⟩
  · rwa [hs.weight,mul_one]
  · exact hs.lower hx (hq.fits.sub hq.fits_error') (hq.fits.sub hq.fits_error)
      (fun x h => sub_lt_sub_left (hq.slack x h) _) hg
  · exact hs.lower hx (hq.fits.neg.sub hq.fits_error') (hq.fits.neg.sub hq.fits_error)
      (fun x h => sub_lt_sub_left (hq.slack x h) _) kg
  · rw [hs.weight,mul_one]; exact wg

lemma Solo.loop (hs : Solo D m s)
    {p e e' : Prof} (hq : L.UnarySlack s p e e')
    {A : L.H.Bundle} {X : L.Spool} {i b ε}
    (h : L.Move A A p e b)
    (hi : A.StrictIso X.h i) (he : b ≤ ε) :
    L.XApprox H m s 0 p e' ε := by
  obtain ⟨hx, ⟨r,hr⟩, u,hu⟩ := hs.motion hq h hi hi
  exact hs.issue hq.fits hq.fits_error'
    (D.ticket_zero _ _ (r := r) hx u hu.lower hu.upper (fun j => ⟨_,hr j,hu.cost j⟩))
    (h.nonneg.trans he) he

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
