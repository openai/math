module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quote

/-!
# Two-reading gap on a unary wager

A separation law local to one physical outpost at a split prime.

Two ordinary chamber readings differing on one step in use.
Then, irrespective of the two winning ordinary tenders, the rank
of their join is substantially above currency.

This scope discrepancy is on the factor itself (which need not
detect the entire scope difference). The changed step need not be
in a *particular* badge — the word is unary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wand

open Supply Filter
open scoped _root_.Topology

variable [GenericKit.{0}] [VelocityKit.{0}] {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

/-- Salary denominator, the year currency. -/
abbrev rent (o : Outpost B) {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
    (t : Terrain l y) (A : Badges) (z : Badge → ℕ) :=
  t.sched.harvest A * t.unit B.gears (A.withZoom z)

variable (S) in
def Strays (o : Outpost B) : Prop :=
  ∀ {l l' : S.Scope o.p} {y : ℕ → S.QuakeShape}
    {t : Terrain l y} {t' : Terrain l' y}
    {I : Type} {U : UFrame I} {f A z},
    t.Legal f → t'.Legal f → l.theta = 1 → l'.theta = 1 →
    t.colors = t'.colors → t.side = t'.side →
    Tender.Rate U f A z →
    ∀ {j}, j ∈ A.slots → (y j).Ordinary →
    ∀ {e}, l.τ.comp ((y j).step e).factor ≠ l'.τ.comp ((y j).step e).factor →
    ∀ {m m' : ∀ i, o.Cuts S (A.withZoom (z i))},
      Tender.Pass (Tender.actual o (fun _ => t)) U A z m →
      Tender.Pass (Tender.actual o (fun _ => t')) U A z m' →
      ∀ᶠ i in U.f, 1.3 * rent o t A (z i) ≤ rk (m i ⊔ m' i)

variable {o : Outpost B} {l l' : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {t : Terrain l y} {t' : Terrain l' y}
  {I : Type} {U : UFrame I} {f : Face} {A : Badges} {z : I → Badge → ℕ}
  {m m' : ∀ i, o.Cuts S (A.withZoom (z i))}

theorem Strays.latch (h : Strays S o)
    (g : t.Legal f) (g' : t'.Legal f)
    (s : l.theta = 1) (s' : l'.theta = 1)
    (c : t.colors = t'.colors) (c' : t.side = t'.side)
    (r : Tender.Rate U f A z)
    {j} (hj : j ∈ A.slots) (d : (y j).Ordinary)
    (p : Tender.Pass (Tender.actual o (fun _ => t)) U A z m)
    (q : Tender.Pass (Tender.actual o (fun _ => t')) U A z m')
    (freq : ∃ᶠ i in U.f, rdist (m i) (m' i) ≤ 0.2 * rk (m i))
    (e) : l.τ.comp ((y j).step e).factor = l'.τ.comp ((y j).step e).factor := by
  by_contra ne
  have big := h g g' s s' c c' r hj d ne p q
  have v := (g.climate (.of_forall fun _ => rfl)).valid r.toOn
  have cost : 0 < t.sched.harvest A := v.strict.harvest_pos
  obtain ⟨n, -, low⟩ := Query.exists_toll_lt (show 0 < t.sched.harvest A / 20 from by positivity) 0
  obtain ⟨i, close, tall, hit⟩ := (freq.and_eventually (big.and (p n))).exists
  have cheap : rk (m i) < 1.05 * rent o t A (z i) := by
    rw [rent, ← mul_assoc]
    have pay := hit.1
    change rk (m i) ≤
      (t.sched.harvest (A.withZoom (z i)).forget + Query.toll n) *
      t.unit B.gears (A.withZoom (z i)) at pay
    rw [Badges.forget_withZoom] at pay
    exact pay.trans_lt (mul_lt_mul_of_pos_right (by linarith) (t.unit_pos ..))
  have gap := gap_le_rdist (m' i) (m i)
  rw [gap_eq, sup_comm, rdist_comm] at gap
  linarith [mul_pos cost (t.unit_pos B.gears (A.withZoom (z i)))]

end OAI.NumberTheory.Langlands.LatticeModifications.Wand
