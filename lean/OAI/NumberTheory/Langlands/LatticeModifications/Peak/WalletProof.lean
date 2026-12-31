module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.SlotProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Auditor

/-!
# Wallet assembled from the funding, tariff, carry, audit and facade results
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open DG Supply PIT Wall Lab _root_.CategoryTheory

variable {r : Wall.Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {o : v.Bids} {i : v.Ramp x} {h : v.Linked i o}

open Test

variable [BookLaw] [Price.InitialAPI] [BUP.Law] [CoeffLaw] [TariffLaw] [CarryLaw]

lemma Pod.Lit.audit {d : ℕ} (u : x.Lit d) {p : Invoice x.P.dir} (e : p.Eligible) :
    (x.branch p).Audit d := by
  refine Auditor.audit (P := x.P.desk) (L := orthant x.F) (o := x.P.dir.old) (S := x.test)
    (m := fun C d => (x.edict.relief (x.P.bill d)).mark C) (p := p)
    ⟨inferInstance,u.rich,u.bond.healthy.valid,u.valid,?_⟩ e
  intro C D F z
  exact (Collapse.Mark.backsMap_mk _ _ (F.rep.post x.test.T.bar)).mpr
    (CarryLaw.post _ _)

variable [ReliefAPI] [OperatorLaw] [Probe.PricingAPI] [RFLaw] [AuditLaw]

private theorem face {d D : ℕ} (u : x.Lit d) (w : v.Lit o D)
    {p : Invoice x.P.dir} (e : p.Eligible)
    (g : v.m.IsRamp i.map)
    (hx : (orthant x.F).Pos (qr x.H))
    {M : Metal} (c : M.price.Complete) (j) {sat} :
    Facade.Face (v.stall o M j) h sat y (x.branch p) p
      (g.good.deskHom g.mount.healthy) := by
  have a := u.audit e
  refine ⟨e, a.safe, fun f => ⟨_,a.bench M c f⟩, ?_, ?_, fun _ _ _ _ _ s =>
    s.slot g u w hx e c _ _⟩
  · intro f
    obtain ⟨k,b⟩ := a.cap
    exact ⟨a.charge M c f, k, b.funds M c f⟩
  · intro f
    obtain ⟨k,b⟩ := (AuditLaw.plumb a hx).tied
    exact ⟨k,(b.good M c f).capped⟩

theorem Duo.purse_works [Facade.Law] {t : Duo x y v} {h : t.Links o} {u z D d : ℕ}
    (l : x.Lit u) (n : y.Lit z) (w : v.Lit o D)
    {p : Invoice x.P.dir} {q : Invoice y.P.dir}
    {μ δ vol : ℝ} {b : Budget} (pos : 0 < d) (le : d ≤ D) (av : 0 < vol)
    (s : Ceremony t.saddle x.H y.H d t.C μ b δ p q) :
    (t.purse D d μ b δ vol p q).Ready t ∧ Guaranteed h (t.purse D d μ b δ vol p q) := by
  obtain ⟨ep,eq⟩ : p.Eligible ∧ q.Eligible := by
    rcases s.balanced with (⟨rfl,rfl⟩ | ⟨_,_,_,_,a,c,_⟩)
    · constructor <;> exact fun i hi => (Finset.notMem_empty i hi).elim
    · exact ⟨a.eligible,c.eligible⟩
  have hx : (orthant x.F).Pos (qr x.H) :=
    fun i => Rat.cast_pos.mpr (s.good.pos_x i)
  have hy : (orthant y.F).Pos (qr y.H) :=
    fun i => Rat.cast_pos.mpr (s.good.pos_y i)
  have r : (t.purse D d μ b δ vol p q).Ready t :=
    ⟨AuditLaw.plumb (l.audit ep) hx,AuditLaw.plumb (n.audit eq) hy,
      Climb.key_ok pos le (Rat.cast_pos.mpr s.good.pos),
      rfl,mul_nonneg (b.margin_nonneg _) s.nonneg,av⟩
  refine ⟨r,?_⟩
  intro sat ask M c C inst Γ f V Z inp R
  have j := (w.rich.priced c).feasible
  have both : Facade.Both h sat (v.stall o M j) (t.purse D d μ b δ vol p q) D d μ b δ p q :=
    ⟨c,w.good c j,ask,r,rfl,rfl,s,
      face l w ep s.good.left hx c j,face n w eq s.good.right hy c j⟩
  exact Facade.Law.settles both (V.wick w.toFunded (fun i => (hx i).le) _) R

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
