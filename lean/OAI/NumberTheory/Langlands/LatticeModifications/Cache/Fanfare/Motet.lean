module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Kick
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Conduct.ConductCompare

/-! # Bounds and raw comparison for any lit drum -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG Supply Emission PIT

noncomputable section

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
variable {h : Perch x U F G m}

open scoped Topology

omit [Serre.Available.{0}] in
lemma cheap {C D : TriCat.{0}} {P : Price C} {Q : Price D} {F : C ⥤ D}
    {r} (h : P.Factor Q F.obj r) : P.MapBounded Q F := by
  have k : P.Strict Q F 0 :=
    ⟨fun _ _ hx => by rw [sub_zero]; exact h.high hx,
      fun _ _ hx => by rw [add_zero]; exact h.low hx⟩
  exact ⟨⟨_, k.sends⟩, ⟨_, fun x => (h.mass x).le⟩⟩

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
variable {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M}
variable {A : Ac.{0}} [Tensor A]
  {e : Performance h.X A} {u : Podium h A}
variable {q : h.tY.Packet} (b : Tight t q)

namespace Kick

omit [GeneralizedBooleanAlgebra M] in
lemma estimate (p : u.Lights e) :
    let r := u.c.rank (u.c.via (drum t b))
    Tendsto (annualSize t q) U.f (𝓝 r) ∧
      ∀ z ∈ F.cone.tube,
        let P := h.vX.P.price z
        P.Factor P (seat b u e).ob r ∧ P.MapBounded P (seat b u e).h := by
  obtain ⟨_, ps, _⟩ := p.plays
  refine ⟨?_, fun z hz => ⟨p.revel.factor _ hz, cheap (p.revel.factor _ hz)⟩⟩
  rw [ps.good.clear.weight]
  exact Bench.Thread.tendsto (drum t b)

end Kick

variable [Years.SummerLaw] [Shuttle.TicketLaw]
variable (k : Festive h)

/-- Spin property supplied through Waltz. -/
def Spun : Prop :=
  ∀ {A : Ac.{0}} [Tensor A] {e : Performance h.X A} {u : Podium h A}
    {s : u.Cue e.action}, (ps : s.Plays) → CanSpin s ps.op

variable (w : Spun (h := h))

include k w

omit [GeneralizedBooleanAlgebra M] in
lemma festive_tuning (rt : ∀ v, t.HereX v q) : Tuned t q := by
  obtain ⟨l⟩ := k.intake
  obtain ⟨_, ps, _⟩ := (k.X.lights .direct).plays
  have c := Kick.conduct (tight rt) l (w ps)
  exact ⟨_, inferInstance, ⟨c⟩⟩

variable [MoritaLaw]

lemma raw_iso {a : h.Hull M} (V : t.Voucher a) (hq : t.HotY q)
    {s : u.Cue e.action} (ps : s.Plays) (l : Intake h) :
    ∃ i : (a.T q).src ≅ (Kick.seat b u e).comp h.j,
      ∀ v, (V.X v q hq).iso.hom = atV i.hom (h.run.obj v) ≫
        (Kick.seat b u e).h.map (l.iso v).hom ≫
        (s.sit (input h v) (drum t b)).hom :=
  (fromVoucher V hq).lift k (Kick.conduct b l (w ps))

lemma festive_tolls {a : h.Hull M} (V : t.Voucher a) (hq : t.HotY q) :
    Tolls t a q := by
  have p := k.X.lights .direct
  obtain ⟨_, ps, _⟩ := p.plays
  obtain ⟨l⟩ := k.intake
  obtain ⟨i, _⟩ := raw_iso (voucher_tight V hq) k w V hq ps l
  exact ⟨_, _, ⟨i.symm⟩, Kick.estimate _ p⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
