module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.Echo
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSeat
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalPennantLiftAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.EchoOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CarriageMor
import OAI.NumberTheory.Langlands.FundamentalCurve.Pennant.MapLift

/-! # Carrying isogenies

Two compatible seats in renewed pennants: can carry any isogenies
between the input sequences to horizontal slots, retelling their jets
under realization via the passage.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RenewSeat.Carries
open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G]
    {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {l : t.Label G} {m : PrimeMotion P G}
    {I : Type} {U : UFrame I}
    {p : Passage U (fun _ => R) R}
    {X Y : Pennant P L G} {v : Place R} {c : I → ℝ}

private theorem seq_iso {R S T : Arith} (j : AddMap R S) (k : AddMap S T) (u : R.Isogeny) :
    (j.seq k).isogeny u = k.isogeny (j.isogeny u) := by
  rw [AddMap.isogeny, AddMap.isogeny, Isogeny.mk.injEq]
  exact ⟨j.seq_bundle k _, j.seq_bundle k _, HEq.rfl⟩

theorem liftEcho
    (u : I → m.H.Isogeny)
    {a : RenewSeat p m false l l c (fun i => (u i).src) X}
    {b : RenewSeat p m false l l c (fun i => (u i).tgt) Y}
    (h : a.Carries b v)
    (hx : X.LiftKit l m false)
    (hy : Y.LiftKit l m false)
    (w : ℝ) {f} (ok : l.SlotOK 0 f) :
    let S := m.D.sub.stage false
    ∃ r : m.H.Isogeny,
      r.src = X.slotH S w f ∧ r.tgt = Y.slotH S w f ∧
      p.Retells S.realize.toMap
        (fun i => (S.jet S l m.sample (w + c i) 0 f).isogeny (u i)) r := by
  intro S
  let rr := carryRel (fun i => (u i).src) (fun i => (u i).tgt) (fun i => (u i).f)

  have lift : Post.Liftable (fun i => m.twist false v (c i)) U rr := by
    unfold Post.Liftable rr
    rw [carryPost]
    apply carryLift
  obtain ⟨z,hz,hzz⟩ := h.simple rr lift
  have zL := hzz w ok
  unfold rr at zL
  rw [carryPost] at zL
  have e := hz.covers (hx.ready ok) (hy.ready ok) w
  obtain ⟨iso,ret⟩ := Passage.retells_via (m := S.realize.toMap)
    (fun i => (S.jet S l m.sample (w + c i) 0 f).isogeny (u i))
    _ _ (z.slotH S w f) (fun i => (m.atSlot false l (w + c i) f).isogeny (u i))
    (funext fun i => seq_iso _ _ _)
    (a.slot w ok) (b.slot w ok) e.src.iso e.tgt.iso
    (e.eq.trans (congrArg _ zL.mor.symm))
  exact ⟨_,rfl,rfl,ret⟩
