module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Service
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Stock
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal
import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Gain
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap

/-!
# Gifts buy earnings

Take near optimal Hall tests at tenant stars (cf. `Hum.Wins.lower`).
Use the payer input intersected with the priced cut;
this costs at most the allowed deficit threshold.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Mirror Epic
open scoped Ac ENNReal

namespace Service

section year
variable {g : Gear} {X Y Z : g.N} (A : g.c.Cut X) (B : g.c.Cut Y)
  (C : g.c.Cut Z) (f : Mor (X ⊗ₒ Y) Z) (x : Spigot Y)
  {F : g.N} (T : g.c.Cut (Y ⊗ₒ F))

private structure Hall (δ : ℝ) {D E : g.N}
    (P : g.c.Cut (X ⊗ₒ D)) (Q : g.c.Cut (Y ⊗ₒ E))
    (R : g.c.Cut (Z ⊗ₒ (D ⊗ₒ E))) : Prop where
  a : P ≤ g.c.wr A D
  b : Q ≤ g.c.wr B E
  lead : g.c.Leads (g.g.rect P Q) (Palet.swim f D E) R
  deficit : gap (g.c.wr B E) (Q ⊔ g.c.wr ⊥ E) ≤ gap (g.c.wr B F) T
  price : gap (g.c.wr A D) P + gap R (g.c.wr C (D ⊗ₒ E)) ≤ g.c.fee x A f C + δ

private lemma hall (δ : ℝ) : ∃ D E P Q R, g.c.rank D = 1 ∧ g.c.rank E = 1 ∧
    (g.g.Star F T x → 0 < δ →
      Hall A B C f x T δ (D := D) (E := E) P Q R) := by
  by_cases h : g.g.Star F T x ∧ 0 < δ
  · obtain ⟨D, P, R, hd, a, c, lead, price⟩ := h.1.hall A f C h.2
    have hf := h.1.floats.rank
    refine ⟨D, F, P, g.c.wr B F ⊓ T, R, hd, hf,
      fun _ _ => ⟨a, inf_le_left, ?_, ?_, ?_⟩⟩
    · exact le_trans (g.c.map_mono _ (g.g.rect_mono le_rfl inf_le_right)) lead
    · apply (gap_anti_right le_sup_left _).trans
      unfold gap
      rw [← inf_assoc, inf_idem]
    · rw [Palet.gap_def, Palet.gap_def, inf_eq_right.mpr a, inf_eq_right.mpr c,
        Palet.size_wr, Palet.size_wr, g.c.isRank.tensor, hd, hf, mul_one, mul_one, mul_one]
      exact price
  · exact ⟨_, _, ⊥, ⊥, ⊥, g.c.unit_rank, g.c.unit_rank, fun s p => (h ⟨s,p⟩).elim⟩

end year

variable {I : Type} {U : UFrame I}

open Hum (edge gain)


section
variable {d : Pillar.Cash U} {t : ℝ} {v : I → ℝ}

private lemma pays_gain (h : d.pays v t) :
    gain U d.unit v = ENNReal.ofReal t :=
  tendsto_nhds_unique (Hum.gain_tendsto' d.pos _) (ENNReal.tendsto_ofReal h)

private lemma max_gain (h : d.max t v) :
    gain U d.unit v ≤ ENNReal.ofReal t := by
  have eq : ENNReal.ofReal (max t 0) = ENNReal.ofReal t := by simp [ENNReal.ofReal_max]
  rw [← eq]
  apply (Hum.gain_le_iff d.pos (le_max_right ..)).mpr
  intro ε he
  filter_upwards [h ε he, d.pos] with i hi pos
  exact (div_le_iff₀ pos).mp (hi.trans (add_le_add_left (le_max_left ..) _))

private lemma min_gain (nonneg : ∀ i, 0 ≤ v i)
    (h : ENNReal.ofReal t ≤ gain U d.unit v) :
    d.min t v := by
  intro ε he
  by_cases p : 0 < t - ε
  · have l : ENNReal.ofReal (t - ε) < ENNReal.ofReal t :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg p.le).mpr (sub_lt_self _ he)
    filter_upwards [(Hum.gain_tendsto' d.pos _).eventually (lt_mem_nhds (l.trans_le h))]
      with i hi using sub_le_iff_le_add.mp (lt_of_not_ge
        (fun e => (ENNReal.ofReal_le_ofReal e).not_gt hi)).le
  · filter_upwards [d.pos] with i pos
    exact sub_le_iff_le_add.mp ((not_lt.mp p).trans (div_nonneg (nonneg i) pos.le))
end


variable {g : I → Gear} {L : Shelves g} {S : Type*}
  {X Y Z : Wire g} {p : Register U g S X} {q : Register U g S Y} {r : Register U g S Z}

private lemma within {s : Hum.Sleeve X} {P}
    (h : ∀ᶠ i in U.f, P i ≤ s.cap i) :
    s.within U P :=
  (Hum.gain_congr s.m (h.mono fun _ h => gap_eq_zero.mpr h)).trans (Hum.gain_zero ..)

open Hum (carry)
variable {a a' b c : S → ℝ} {x t e : ℝ} {f : Pair X Y Z}

private lemma lower {A A' D} (fiscal : p.Fiscal x)
    (ha : p.crate.Room a) (ha' : p.crate.Room a')
    (fa : p.Full a A) (fa' : p.Full a' A')
    (hd : Hum.Light D) (P : Hum.Cut (pair X D)) :
    ENNReal.ofReal (p.gain a a') ≤
      edge U p.money.unit (carry A D) P + edge U p.money.unit P (carry A' D) := by
  have h : p.money.pays (fun i => gap ⊤ (A' i) - gap ⊤ (A i)) (p.gain a a') := by
    unfold Pillar.Cash.pays
    simp_rw [sub_div]
    exact Tendsto.sub (fiscal.value fa' ha') (fiscal.value fa ha)
  rw [← pays_gain h]
  refine le_trans (Hum.gain_mono _ ?_) (Hum.gain_add_le _)

  refine .of_forall fun i => le_trans ?_ (gap_triangle ..)
  rw [Hum.carry, Hum.carry, Palet.gap_wr, show (g i).g.c.rank (D i) = 1 from hd i, mul_one]
  exact sub_le_iff_le_add'.mpr (gap_triangle ..)

lemma honors
    (stock : ∀ᶠ i in U.f, Stock (L i)) (fiscal : p.Fiscal x)
    (par : Par p.money r.money) (ha : p.crate.Room a) (ha' : p.crate.Room a')
    (he : 0 ≤ e) (tip : p.Tip q r f a a' b c t e) :
    p.Honors q r L f a b c t (p.gain a a' - e) := by
  intro A B C fa fb fc F T w lease deficit
  obtain ⟨A', fa'⟩ := fiscal.exists_full ha'
  refine min_gain (fun i => ?_) ?_
  · unfold Earn Palet.fee
    rw [Palet.cost_gap]
    exact gap_nonneg ..
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  choose D E P Q R hd hey hall using fun i =>
    hall (A i) (B i) (C i) (f i) (w i) (T i) ((ε : ℝ) * p.money.unit i)
  have ae := ((Lease.star lease stock).and p.money.pos).mono fun i h =>
    hall i h.1 (mul_pos (NNReal.coe_pos.mpr hε) h.2)
  have bound := tip fa fa' fb fc D E hd hey (fun _ => P) (fun _ => Q) R
    (fun _ => ae.mono fun _ h => h.lead)
    (fun _ => within (ae.mono fun _ h => h.a))
    (fun _ => within (ae.mono fun _ h => h.b))
    (fun _ => le_trans (Hum.gain_mono _ (ae.mono fun _ h => h.deficit)) (max_gain deficit))
  simp only [Hum.coins, Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, div_one] at bound
  change edge U p.money.unit P (carry A' D) ≤
    edge U r.money.unit R (carry C (pair D E)) + ENNReal.ofReal e at bound
  unfold edge at bound
  rw [← Hum.gain_meter _ par] at bound
  rw [ENNReal.ofReal_sub _ he, tsub_le_iff_right]
  refine (lower fiscal ha ha' fa fa' (D := D) hd P).trans
    ((add_le_add le_rfl bound).trans ?_)
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  rw [edge, ← Hum.gain_add _ (.of_forall (fun _ => gap_nonneg ..))
    (.of_forall (fun _ => gap_nonneg ..)),
    ← ENNReal.ofReal_coe_nnreal, ← Hum.gain_const_mul_meter p.money.pos]
  exact le_trans (Hum.gain_mono _ (ae.mono fun _ h => h.price)) (Hum.gain_add_le _)

end Service

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
