module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Setting
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spin
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Back.Paint
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.ED.Fabric
import OAI.NumberTheory.Langlands.ED.Gauge.Spectator
import OAI.NumberTheory.Langlands.ED.Pairing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic

/-!
# Weaving slot airs
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
open Pairing ED Forms
variable [Division] [Algebra K0 B.k] [L.BenchKit] [L.Running]
open scoped BenchKit
variable {X Y : L.Spool} {d : Type} [Fintype d]
variable [Division.Laws] [PencilExtension.{0}] [HaveDiffuse] [Framed.ProductLaw]
variable [L.Outlook]
variable {e : Type} [Fintype e] {Z : L.Spool}

public theorem Air.Good.sew
    (hr : ∀ a, L.H.kEnd (L.scalarHom (algebraMap K0 B.k a)) = L.hScalar a)
    {s : Air d X} (h : s.Good)
    {G : Diagram e L.H.B} (P : L.Plaque G)
    (hz : Z.Pos) {x : Mor Z.h.inB Z.h.inB} (hx : x.Diffuse) :
    ∃ (q : Air (d ⊕ e) (X.tensor (P.spool.tensor Z))),
      q.Good ∧ Setting s q (G.post (tRight Z.h.inB)) ∧
        ∃ a b, s.tube.Weave P.still.tube q.tube a b := by
  obtain ⟨C, τ, a, b, j, hj, hτ, ha, hb⟩ :=
    h.paints.product_frame P.still_good.paints valid_gridBack (Z := Z) hx s.p P.p
  have hv : L.hScalar.Valid := Outlook.valid
  have hG := P.horizontal.spect hv hz
  have box (z) := (h.hor z).product_cross hv hG
  have hor (z) := (h.hor z).product hG (box z)
  have read : (P.g.spect Z.h).Reads P.p
      (fun c => KEnd.hom (P.spool.wr Z (P.act c))) := by
    intro W V u
    rw [Gauge.op_spect,P.reads]
    rfl
  choose g read split lat using fun z =>
    exists_weave (g' := P.g.spect Z.h) (σ := (P.spool.wr Z).comp P.act)
      hv hr hj (τ := τ z) (ha z) (hb z)
      (h.reads z) read (box z).splitting (hor z)
  have based (z) : (g z).Based := by
    rw [Gauge.Based,← Width.sum_zero_zero,lat]
    exact Gauge.tensor_finite (h.based z) (P.strict.based.spect Z.h)
  have strict : (P.g.spect Z.h).Strict := fun V =>
    Bundle.StrictIso.tensor (P.strict V) (Bundle.strictIso_refl Z.h)
  refine ⟨⟨_,g,C,j,τ⟩,
    ⟨h.pos.tensor (P.spool_pos.tensor hz),hτ,hor,based,read⟩,
    ⟨(P.g.spect Z.h).e, _, strict,split⟩,
    a,b,hz,hj,ha,hb,fun z W V => (lat z W V).trans ?_⟩
  exact congrArg _ (P.g.lat_spect Z.h V)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
