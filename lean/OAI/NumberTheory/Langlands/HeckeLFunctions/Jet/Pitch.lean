module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Vault
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mount
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WireEnd
public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FramePositive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Beam
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Local

/-!
# Putting rising tapes on a wire
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ArithmeticIntersections Arith FundamentalCurve Tower ED

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)
    [Algebra K0 B.k] {d : Type} [Fintype d]

structure Pitch (d : Type) [Fintype d] where
  X : B.R.NG
  A : Diagram d L.H.B
  g : Gauge A (L.wire X)
  C : CommAlgCat.{0} B.k
  p : Framed B.k d C
  f : C →ₐ[B.k] L.wireEnd X

variable {L}

structure Pitch.Rings (s : Pitch L d) (U : Width d) : Prop extends Dawn L U s.A where
  mass : (L.wire s.X).rank = 1
  many : Trop.ManyUnits B.k s.C
  rat (b) : (L.wire s.X).Rat (L.wire s.X) (KEnd.hom (s.f b))
  strict : s.g.Strict
  reads : s.g.Reads s.p (fun b => KEnd.hom (s.f b))

def Pitcher (L : T.Level) : Prop :=
  ∀ {d : Type} [Fintype d] (U : Width d) (z : (d → ℂ) →ₗ[ℂ] B.heightScalar.H),
    (∀ x, z x ∈ L.height) →
    ∃ s : ℕ → Pitch L d, (∀ n, (s n).Rings U) ∧ Rises L (fun n => (s n).A) z

variable [HavePricing] [Uncountable B.k]

private lemma widen {U : Width d} {A} (h : Dawn L U A)
    {X : B.R.NG} (r : (L.wire X).rank = 1) {g : Gauge A (L.wire X)}
    {C : CommAlgCat.{0} B.k} {p : Framed B.k d C}
    {f : C →ₐ[B.k] L.wireEnd X}
    (hg : g.Strict) (hp : g.Reads p (fun b => KEnd.hom (f b)))
    (hf : ∀ b, (L.wire X).Strict (L.wire X) (KEnd.hom (f b))) :
    ∃ s : Pitch L d, s.Rings U ∧ s.A = A := by
  let t := Reading.fixed f
  let D := CommAlgCat.of B.k t.Local
  have : ((L.wire X).meter L.scalarHom).Regular :=
    (HavePricing.priced ..).regular
  have ok : t.OK ((L.wire X).meter L.scalarHom) :=
    Reading.ok_fixed fun b => (Bundle.meter_rat _).mpr (hf b).rat
  refine ⟨⟨X,A,g,D,p.map t.inc,t.localize.eval 0⟩,
    ⟨h,r,ok.manyUnits,fun b => (Bundle.meter_rat _).mp (ok.localize.rat _ _),hg,?_⟩,rfl⟩
  intro V W x
  refine (hp x).trans (congrArg KEnd.hom ?_)
  exact (Reading.localize_inc (r := t) 0 _).symm

variable [L.Stock] [L.Outlook] [Division.Laws] [PencilExtension.{0}]
    [B.R.Coherent] [L.H.Compatible] [DeviationAPI]
    (f : L.hScalar.StrictFraming L.scalarHom)
include f

private lemma amplify {U : Width d} {A} (h : Dawn L U A) :
    ∃ s : Pitch L d, s.Rings U ∧ gram s.A = gram A ∧
      ∀ x, B.heightScalar.vec (L.realDiagram s.A) x =
        B.heightScalar.vec (L.realDiagram A) x := by
  have a : L.hScalar.Valid := Level.Outlook.valid
  obtain ⟨P,X,g,C,p,t,r,m,c,b,-,u⟩ := L.exists_mount a f h.horiz
  let Z := L.wire P
  have zp : 0 < brank Z.inB := zero_lt_one.trans_eq r.symm
  have zn : Z.dNeg 0 = 0 :=
    le_antisymm ((Z.dNeg_le_dAbs _).trans_eq (Z.neutral_iff_dAbs.mp (L.wire_neutral P)))
      (Z.dNeg_nonneg _)
  have d : Dawn L U (A.post (tRight Z.inB)) := by
    refine ⟨h.horiz.spect a zp, (brank_tensor _ _).trans ?_, ?_⟩
    · rw [h.rank, one_mul]; exact r
    · have i := Bundle.dNeg_tensor_le (A U) Z 0 0
      rw [add_zero,h.pos,zn,mul_zero,mul_zero,add_zero] at i
      exact le_antisymm i (Bundle.dNeg_nonneg ..)
  obtain ⟨s,l,e⟩ := widen d (m.trans h.rank) c b u
  refine ⟨s,l,?_⟩
  rw [e]
  exact ⟨funext fun x => funext (Level.Outlook.gram_spect h.horiz zp x),
    L.spect_real (Level.Outlook.ambient_valid L) h.horiz zp⟩

theorem pitcher (h : Vault L) : Pitcher L := by
  intro e _ U z hz
  obtain ⟨A,l,r⟩ := h U z hz
  choose s hs hg hv using fun i => amplify f (l i)
  refine ⟨s,hs,fun x => (r.vec x).congr fun i => (hv i x).symm,fun x y => ?_⟩
  exact (r.gram x y).congr fun i => by rw [hg]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
