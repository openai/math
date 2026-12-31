module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Invitation
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PowerAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.Stock.Inert
public import OAI.NumberTheory.Langlands.TFun.Coeff

/-! # Reachable charges by acceleration -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}


open _root_.CategoryTheory Filter
open scoped Topology

structure Starlight.Bright (f : Starlight) : Prop where
  inert : f.W.Inert
  current : Current f.H
  rote : f.W.A.Rote (.id _)

namespace Objective
variable (O : Objective (f.years I) U F m)

abbrev later := Lab.Catalog.family U (fun _ => O.venue)
abbrev future := O.later.K O.later.canon
abbrev Acc := O.venue.C ⟶ O.future.cat

end Objective

abbrev Starlight.bank (f : Starlight) (U : UFrame I) : Bank (f.A U) :=
  stepBank U (fun _ => f.H)

/-- Charge seen as a limit of (possibly varying) charges on representatives. -/
def Beckons {α : Type*} [TopologicalSpace α]
    (d : O.Acc) (ψ : I → O.C → α) (χ : O.C → α) : Prop :=
  ∀ Y (X : O.future.pre.Obj),
    Nonempty (Iso (d.obj Y) (O.future.ob X)) →
      Tendsto (fun i => ψ i (X.val i)) U.f (𝓝 (χ Y))

variable {g : Focus O} {e : Spool f U}

structure Forecast (d : O.Acc)
    (k : Mount e g) (P : Price O.C)
    {a : O.Scope} (u : a.Open) (r : Lens g)
    {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
    (band : (r.album a).Band p) (b : Budget) : Prop where
  spark {ψ : I → O.C → ℝ} {χ} :
    (∀ i, Spark (k.showpiece.action.restrict (U.rankedDiagT f.H)) P (ψ i)) →
    Beckons d ψ χ →
      Powered (f.bank U) ((k.setup r u).booth band b P).station χ
  quotes {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N]
    {j : TFun N f.H} {ψ : I → O.C → ℝ} {χ} {L : ℝ} :
    Greeting j → j.HC →
    0 < L → (∀ i, ψ i ∈ Calibration.dir (k.invite j) P) →
    (∀ i, Calibration.Bound P (ψ i) L) →
    Beckons d ψ χ →
      Quotes (f.bank U) ((k.setup r u).booth band b P).station χ (100 * L)

theorem Forecast.cquotes {d : O.Acc} {k : Mount e g} {P : Price O.C}
    {a : O.Scope} {u : a.Open} {r : Lens g}
    {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
    {band : (r.album a).Band p} {b : Budget}
    (h : Forecast d k P u r band b)
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N]
    {j : TFun N f.H} (g : Greeting j) (hc : j.HC)
    {ψ : I → O.C → ℂ} {χ} {L : ℝ} (pos : 0 < L)
    (hadm : ∀ i, Calibration.Admits (k.invite j) P (ψ i))
    (bound : ∀ i X, ‖ψ i X‖ ≤ L * P.mass X) (rise : Beckons d ψ χ) :
    Deal.CQuotes (f.bank U) ((k.setup r u).booth band b P) χ (100 * L) :=
  ⟨h.quotes g hc pos (fun i => (hadm i).1)
    (fun i X => (Complex.abs_re_le_norm _).trans (bound i X))
    (fun Y X e => (Complex.continuous_re.tendsto _).comp (rise Y X e)),
   h.quotes g hc pos (fun i => (hadm i).2)
    (fun i X => (Complex.abs_im_le_norm _).trans (bound i X))
    (fun Y X e => (Complex.continuous_im.tendsto _).comp (rise Y X e))⟩

/-- Uniform acceleration conclusion, at every price in the venue tube. -/
def Tomorrow (g : Focus O) (d : O.Acc) : Prop :=
  ∀ {e : Spool f U} (k : Mount e g) {a : O.Scope} (u : a.Open) (r : Lens g)
    {z}, z ∈ O.L.tube →
    ∀ {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
      {band : (r.album a).Band p} {b : Budget},
      band.Fits b (O.venue.P.price z) → Forecast d k (O.venue.P.price z) u r band b

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
