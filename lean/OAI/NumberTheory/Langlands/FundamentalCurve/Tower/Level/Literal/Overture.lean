module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Voice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.LiteralChoir
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Blend
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Encode

/-!
# Ready to make instruments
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


variable [L.Outlook]

theorem audition [L.Mint] (c : Choir L) (h : RiseLaw L) :
    Audition (troupe L n) := by
  intro i d _ v δ hd
  obtain ⟨q,m,A,r,hq,hm,ha,g,k⟩ := c d v δ hd
  obtain ⟨Z,hz,⟨P⟩,e⟩ := Mint.mount g
  refine ⟨d,_,_,_,_,r,voice_ready P i h,
    voice_voice P i ⟨q,m,A,Z,hq,hm,ha,hz,rfl⟩,?_⟩
  dsimp only
  rw [e]
  exact k

variable [Division.Laws] [PencilExtension.{0}] [Framed.ProductLaw] [HaveDiffuse]

theorem gear
    (hr : ∀ x, L.H.kEnd (L.scalarHom (algebraMap K0 B.k x)) = L.hScalar x)
    (hz1 : Z.h.rank = 1) {t : Mor Z.h.inB Z.h.inB} (ht : t.Diffuse) (hn : 0 < n) :
    Gear (troupe L n) where
  seat := seating Outlook.valid
  blend ha hb := by
    have hz : Z.Pos := zero_lt_one.trans_eq hz1.symm
    obtain ⟨_,_,_,g,k⟩ := blending Outlook.valid hr hn ha hb hz ht
    exact ⟨Z,_,_,_,hz,g,k⟩
  add ha := ⟨Z,adding Outlook.valid hn ha hz1 ht⟩
  showRoll ha := encode hn ha.1.pos ha.2
  enroll := enroll hn

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
