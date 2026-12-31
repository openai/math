module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Shade
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Pairing
import OAI.NumberTheory.Langlands.ED.Fabric
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Spectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Tight

/-!
# Blending instruments
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X Y Z : L.Spool}
variable {d e : Type} [Fintype d] [Fintype e]
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal

variable [SecondCountableTopology T.K] [L.BenchKit] [L.Running]
open scoped BenchKit
open Wires.Denoms


local notation "K" => troupe L n
variable {a : Instrument n d X} {b : Instrument n e Y}
variable (hv : L.hScalar.Valid)

omit [SecondCountableTopology T.K] [L.BenchKit] [L.Running] in
private lemma tight (ha : a.Good) : Tight X (fun p => (a.atPose p).gauge.lat 0) := ha.bounded

include hv

omit [L.Running] in
lemma seating (ha : (K).Ready a) (hz : Z.Pos) : (K).Ready (a.seat Z) := by
  obtain ⟨ga,ca⟩ := ha
  refine ⟨⟨ga.pos.tensor hz,fun p => (ga.horizontal p).spect hv hz,?_,?_⟩,
    fun x => (ca x).wr Z⟩
  · intro p W V u
    change ((a.atPose p).gauge.spect _).op u = _
    rw [Gauge.op_spect,ga.reads]
    rfl
  · change Tight (X.tensor Z) (fun p => ((a.atPose p).gauge.spect _).lat 0)
    simp only [Gauge.lat_spect]
    exact (tight ga).tensor (Tight.base _)


variable [HaveDiffuse]

lemma adding (hn : 0 < n) (ha : (K).Ready a)
    (hz1 : Z.h.rank = 1) {t : Mor Z.h.inB Z.h.inB} (ht : t.Diffuse) :
    ∃ c : Instrument n d (X.tensor Z), ∃ f z, (K).Ready c ∧ a.Adds c f z := by
  obtain ⟨C,τ,f,z,hτ,fresh,hf,e⟩ := Color.fresh ha.2 hn (Z := Z) ht
  have hz : Z.Pos := zero_lt_one.trans_eq hz1.symm
  have g := (seating hv ha hz).1
  refine ⟨⟨C,a.frame.map f,τ,(a.seat Z).atPose⟩,f,z,
    ⟨⟨g.pos,g.horizontal,?_,g.bounded⟩,hτ⟩,
    ⟨hz,rfl,hf,fun _ => rfl⟩,hz1,⟨_,ht,e⟩,fresh⟩
  intro p W V u
  refine (g.reads p u).trans ?_
  change _ = KEnd.hom (τ p (f (a.frame.eval u)))
  rw [hf]; rfl


variable [Division.Laws] [PencilExtension.{0}] [Framed.ProductLaw]

lemma blending
    (hr : ∀ x, L.H.kEnd (L.scalarHom (algebraMap K0 B.k x)) = L.hScalar x)
    (hn : 0 < n) (ha : (K).Ready a) (hb : (K).Ready b)
    (hz : Z.Pos) {t : Mor Z.h.inB Z.h.inB} (ht : t.Diffuse) :
    ∃ c : Instrument n (d ⊕ e) (X.tensor (Y.tensor Z)),
      ∃ f g, (K).Ready c ∧ a.Mix (b.seat Z) c f g := by
  obtain ⟨C,τ,f,g,j,hj,hτ,hf,hg⟩ :=
    Color.product_frame ha.2 hn hb.2 (Z := Z) ht a.frame b.frame
  have ga := ha.1
  have gb := (seating hv hb hz).1
  have box p := (ga.horizontal p).product_cross hv (gb.horizontal p)
  have hor p := (ga.horizontal p).product (gb.horizontal p) (box p)
  choose gs read split lat using fun p =>
    exists_weave (σ := (b.seat Z).act p) hv hr hj (τ := τ p) (hf p) (hg p)
      (ga.reads p) (gb.reads p) (box p).splitting (hor p)
  refine ⟨⟨C,j,τ,fun p => ⟨_,gs p⟩⟩,f,g,
    ⟨⟨ga.pos.tensor gb.pos,hor,read,?_⟩,hτ⟩,
    hj,hf,hg,fun p => ⟨_,split p⟩⟩

  change Tight (X.tensor (Y.tensor Z)) (fun p => (gs p).lat 0)
  rw [← Width.sum_zero_zero]
  simp only [lat]
  exact (tight ga).tensor (tight gb)

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
