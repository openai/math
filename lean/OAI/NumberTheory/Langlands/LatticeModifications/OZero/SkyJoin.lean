module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Join
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Array earnings in a snapshot: a least payout is automatically approachable
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Filter Emolument

variable {I : Type} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Tau (C i)] [∀ i, Measured (C i)]
  {X : ∀ i, C i}
  [Serre.Available.{0}]
  {m : Emolument.Micro U}

open scoped RankMetric in
theorem envelope_of_lub [U.CI]
    {p : Offers m (fun i => Sb (X i))}
    (hp : ZPay.Consolidated p) (ne : Nonempty p.Region)
    {S : Sound U} (scale : ∀ i, S.scale i = m.unit i)
    (b : S.Pic X)
    (least : ∀ a x, S.Shows x a → (b ≤ a ↔ p.Covers x)) (x) :
    p.Envelope x ↔ S.Shows x b := by
  classical
  have below (y z : ∀ i, Sb (X i)) : S.sub y ≤ S.sub z ↔ m.Below y z := by
    simp only [Sound.sub_le_iff, scale, Emolument.Micro.Below]
  obtain ⟨w, wb⟩ := S.exists_shows b
  have cw := (least b w wb).mp le_rfl
  have existsShot s (hs : p.Sparse s) : ∃ a, S.Shows (p.join s) a := by
    have h := (below _ _).mpr (cw s hs)
    rw [wb.val] at h
    exact ⟨⟨_, lt_of_le_of_lt ((elen _).sb_mono h) b.lt⟩, rfl⟩
  let D : Set (S.Pic X) := {a | ∃ s, p.Sparse s ∧ S.Shows (p.join s) a}
  have lub : IsLUB D b := by
    constructor
    · rintro a ⟨s, hs, ha⟩
      exact (ha.le_iff wb).mpr ((below _ _).mpr (cw s hs))
    · intro a ha
      obtain ⟨y,hy⟩ := S.exists_shows a
      apply (least _ _ hy).mpr
      intro s hs
      obtain ⟨c,hc⟩ := existsShot s hs
      exact (below _ _).mp ((hc.le_iff hy).mp (ha ⟨s,hs,hc⟩))
  have : Nonempty D := by
    have hs : p.Sparse (fun _ => ∅) :=
      ⟨ne.some, 0, .of_forall fun _ => by simp⟩
    exact (existsShot _ hs).elim fun a ha => ⟨⟨a, _, hs, ha⟩⟩
  have : IsDirectedOrder D := by
    constructor
    rintro ⟨a,s,hs,ha⟩ ⟨b,t,ht,hb⟩
    refine ⟨⟨a ⊔ b,_,hp.union hs ht,?_⟩,(le_sup_left (a := a) (b := b)),
      (le_sup_right (a := a) (b := b))⟩
    exact (ha.sup hb).congr (.of_forall fun _ => Finset.sup_union.symm)
  have wenv : p.Envelope w := by
    refine ⟨cw, fun ε pos => ?_⟩
    have lim := SupConvergenceClass.tendsto_coe_atTop_isLUB _ _ lub
    obtain ⟨⟨a,s,hs,ha⟩,h⟩ := (lim.eventually (Metric.ball_mem_nhds b pos)).exists
    have e : gap b a < ε := (gap_le_rdist ..).trans_lt (by rw [rdist_comm]; exact h)
    refine ⟨s, hs, ?_⟩
    filter_upwards [(wb.gap ha).eventually (ge_mem_nhds e)] with i hi
    rw [← scale, ← div_le_iff₀ (S.scale_pos _)]
    exact hi
  rw [Sound.Shows, ← wb.val, le_antisymm_iff, below, below]
  exact ⟨fun h => ⟨h.least cw, wenv.least h.covers⟩, fun h => wenv.congr h.2 h.1⟩

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
