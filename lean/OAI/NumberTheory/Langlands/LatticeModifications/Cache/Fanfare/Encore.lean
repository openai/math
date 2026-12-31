module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Motet
public import OAI.NumberTheory.Langlands.Price.Scripts
public import OAI.NumberTheory.Langlands.DG.SeqClient

/-! # Actual drum comparison -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG Supply Emission PIT

noncomputable section

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
variable {h : Perch x U F G m}

def Encore (h : Perch x U F G m) : Prop :=
  ∀ {z}, z ∈ F.cone.tube → ∀ (Y : DGCat.{0}) [Stable Y],
    seq.ScriptUP ((h.vX.P.price z).Pres h.j) h.j Y

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
variable {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M}
variable {A : Ac.{0}} [Tensor A]
  {e : Performance h.X A} {u : Podium h A}
variable [Years.SummerLaw] [Shuttle.TicketLaw]
variable [MoritaLaw] {a : Rack M h.X h.Y h.tX h.tY}

variable (k : Festive h) (last : Encore h)
  (w : Spun (h := h))
  (r : t.Realizes a)
  {q : h.tY.Packet}

include k last w r

lemma tuned_blend
    (p : u.Lights e) (hq : t.HotY q)
    (V : t.Voucher t.hull)
    (b : Tight t q) (s : u.Cue e.action) (ps : s.Plays) (l : Intake h)
    (i : ((a.T q).src).comp h.j ≅ (t.hull.T q).src) :
    ∃ j, Blend t hq V b s l (a.T q).src i j := by
  obtain ⟨z, hz⟩ := k.X.tube
  have dc := k.X.dc hz
  obtain ⟨raw, hr⟩ := raw_iso b k w V hq ps l
  obtain ⟨j, hj⟩ := (last hz h.X).lift_iso
    ((r.boundedT hz hz q hq).1.realizes_pres dc dc)
    (((Kick.estimate b p).2 z hz).2.realizes_pres dc dc)
    (i ≪≫ raw)
  refine ⟨j, fun v => ?_⟩
  rw [hr]
  have c := congrArg (fun f => atV f (h.run.obj v)) hj
  rw [atV_pre, Iso.trans_hom, atV_comp] at c
  erw [← Category.assoc, ← c]
  rfl

lemma tuned_beats (V : t.Voucher t.hull) (hq : t.HotY q) :
    BeatsDrum t q (a.T q).src := by
  obtain ⟨i⟩ := r.T q hq
  obtain ⟨l⟩ := k.intake
  let b := voucher_tight V hq
  refine ⟨b, fun u e p => ?_⟩
  obtain ⟨s, ps, _⟩ := p.plays
  obtain ⟨j, _⟩ := tuned_blend k last w r p hq V b s ps l (Row.srcIso i)
  exact ⟨(Kick.estimate b p).1, ⟨j⟩⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
