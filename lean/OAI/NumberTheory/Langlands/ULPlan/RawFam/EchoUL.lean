module

public import OAI.NumberTheory.Langlands.ULPlan.Batch
public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.WireSys.UL

/-!
# Echo ports

Limit ports where cylinders are computed on representatives realize
wire ultraproducts, provided normalized lengths transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan.RawFam

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
    {P : ULPlan U C} [Serre.Available.{0}] [P.FiniteMass]
    {N : Ac.{0}} [Tensor N] (R : P.RawFam N)
    (a : ∀ i, Porthole (R.cell i)) (b : Porthole R.lim)

def KeepsSize : Prop :=
  ∀ (X) (p : ∀ i, Sb (R.cell i X)), Tendsto (fun i => (len _).sb (p i) / (a i).W) U.f
    (𝓝 ((len _).sb (P.sub (R.lim X) p) / b.W))

theorem keepsSize (hP : P.Transfers (fun i => len (C i)) (len P.cat)) :
    R.KeepsSize a b := by
  have h : Tendsto (fun i => (a i).W) U.f (𝓝 b.W) := by
    simp only [← Porthole.unit]
    exact hP (R.lim _)
  intro X p
  exact (hP.sb (R.lim X) p).div h b.pos.ne'

def KeepsCyl : Prop :=
  ∀ (X Y) (p : ∀ i, Sb (R.cell i X)), b.cyl Y (P.sub (R.lim X) p) =
    P.sub (R.lim (X ⊗ₒ Y)) (fun i => (a i).cyl Y (p i))

/-- Wire ultraproduct through the ports. `cls` is `P.sub`. -/
def echoUL (h : R.KeepsSize a b) (g : R.KeepsCyl a b) :
    WireSys.UL U (fun i => (a i).sys) b.sys where
  cls {X} := P.sub (R.lim X)
  surj {X} := P.sub_surjective (R.lim X)
  tendsto_len {X} := h X
  cls_top {X} := P.sub_top (R.lim X)
  cls_bot {X} := P.sub_bot (R.lim X)
  cls_sup {X} := P.sub_sup (R.lim X)
  cls_inf {X} := P.sub_inf (R.lim X)
  cls_map {X Y} f p :=
    P.sub_push (R.lim X) (R.lim Y) (fun i => (R.cell i).map f) p
  cls_pre {X Y} f p :=
    P.sub_pull (R.lim X) (R.lim Y) (fun i => (R.cell i).map f) p
  cls_cyl Y X p := (g X Y p).symm

end OAI.NumberTheory.Langlands.ULPlan.RawFam
