module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Ledger
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Exchange
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import Mathlib.Tactic.FieldSimp

/-!
# Reporting bills

Economic costs are lengths, thus additive, unlike the residual cost ν.
Conversion identity: residual cost(A to B) = length(A to B) minus
length(τA to B), with appropriate normalization. Thus not necessary to
assume literal inclusions or scalar kills in pricing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar
open PIT Supply Filter
open scoped Ac Topology

section

variable {B : Bench} (p : Lamp B)

def smudge (X : p.C) : Mor X X := p.τ.app X

theorem blur_ν (X : p.C) : p.ν X =
    p.factor * (len p.C X - (len p.C).sb (smudge p X).range) := by
  unfold Lamp.ν
  congr 1
  change _ = _ - (len p.C).sb (p.deep X)
  linarith [(len p.C).sb_add_quot (p.deep X)]

theorem smudge_nat {X Y : p.C} (f : Mor X Y) :
    f ≫ₐ smudge p Y = smudge p X ≫ₐ f := p.τ.natural f

theorem smudge_through {X Y : p.C} (f : Mor X Y) (A : Sb X) :
    (smudge p Y).push (f.push A) = f.push ((smudge p X).push A) := by
  rw [← Mor.seq_push, ← Mor.seq_push, smudge_nat]

theorem blur_sb {X : p.C} (A : Sb X) :
    (len p.C).sb (smudge p A.obj).range = (len p.C).sb ((smudge p X).push A) := by
  rw [← (len p.C).sb_push_monic A.incl_monic, ← Mor.push_top,
    ← smudge_through, Mor.push_top, A.range_incl]

theorem blur_defect {X : p.C} (A D : Sb X) : p.ν (A.defect D) =
    p.factor * (len _ (A.defect D) - len _ (((smudge p X).push A).defect D)) := by
  unfold Sb.defect
  rw [blur_ν, blur_sb, smudge_through]
  rfl

theorem blur_nonneg (X : p.C) : 0 ≤ p.ν X :=
  mul_nonneg p.pos.le ((len p.C).nonneg _)

theorem blur_bound (X : p.C) : p.ν X ≤ p.factor * len _ X := by
  rw [blur_ν]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ ((len p.C).sb_nonneg _)) p.pos.le

end

theorem drop_defect {h : Studio} {X : h.N} (A B : h.g.Cut X) :
    @drop h X A B = len _ (A.defect B) := by
  let L := len h.C
  change L.sb (A ⊔ B) - L.sb B = L.sb (B.proj.push A)
  have t := L.sb_push_add B.proj A
  rw [Sb.ker_proj] at t
  linarith [L.modular A B]

variable {I : Type} {M : Machine I}

theorem pay_station_pos (s : Station I) (m) (i) : 0 < s.unit m i :=
  (s.s i).unit_pos _

theorem pay_station_cash (s : Station I) (p : Lamps M) (m) (i) :
    (costCash s p m).unit i = s.unit m i / (p i).factor := by
  unfold costCash
  simp only [ite_eq_left (div_pos (pay_station_pos s m i) (p i).pos)]

namespace Annual
variable {s : Station I} {p : Lamps M} {m : I → Marker}
  {σ : Type} {O : Orchard σ} {H : Type} [AddCommGroup H]
  {q : Annual s p O H} (v : q.Valid)
include v

theorem cash_eq (m : I → Marker) (i : I) :
    (q.cash m).unit i = (s.unit m i / (p i).factor) * q.rate := by
  simp [cash, v.rate, pay_station_cash]

theorem cash_rebase {f : I → ℝ} {r : ℝ} (h : (q.cash m).pays f r) :
    Tendsto (fun i => (p i).factor * f i / s.unit m i) s.U.f (𝓝 (q.rate * r)) := by
  unfold Cash.pays at h
  refine (h.const_mul q.rate).congr' (Eventually.of_forall fun i => ?_)
  rw [cash_eq v]
  have := v.rate
  have := (p i).pos
  have := pay_station_pos s m i
  field_simp

theorem small_of_raw {X} (h : q.RawSmall m X) : Small s p m X := by
  have t := cash_rebase v h
  rw [mul_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun i => div_nonneg (blur_nonneg ..) (pay_station_pos ..).le)
    (fun i => div_le_div_of_nonneg_right (blur_bound ..) (pay_station_pos ..).le)

set_option backward.isDefEq.respectTransparency.types false in
theorem ble_of_incl {X : Battery M} {F L : ∀ i, (p i).Cut (X i)} (h : q.Incl m F L) : Ble s p m F L := by
  apply small_of_raw v
  unfold Incl at h
  simp_rw [drop_defect] at h
  exact h

theorem quote_of_length {A P Q r} (h : (q.cash m).pays (fun i =>
      @drop (q.shop i) _ (P.cut i (A i)) (Q.cut i (A i))) r)
    (hz : q.Goes A m (P.push p.τ) Q) :
    Tendsto (plateQuote s P Q A m) s.U.f (𝓝 (q.rate * r)) := by
  have k := cash_rebase v h
  have t := cash_rebase v hz
  rw [mul_zero] at t
  rw [← sub_zero (q.rate * r)]
  refine (k.sub t).congr' (Eventually.of_forall fun i => ?_)
  unfold plateQuote
  erw [drop_defect, drop_defect, blur_defect, ← sub_div, ← mul_sub]
  rfl

omit v
variable (u : q.Ready)
include u

theorem Ready.award {h A} (hA : q.Post h A m) {a b} (ha : O.Valid a) (hb : O.Valid b)
    (le : a ≤ b) : q.Goes A m (q.plate h b) (q.plate h a) :=
  (u.stock _ _ _ hA).shelf.anti a b
    (ha.tick u.sound hA.ok.2) (hb.tick u.sound hA.ok.2) le

theorem Ready.lengths {h A} (hA : q.Post h A m) {a} (ha : O.Live (q.z h A) a)
    {w} (hw : 0 < w) :
    (q.cash m).pays
      (fun i => @drop (q.shop i) _ (q.shelf h A a i) (q.shelf h A (addC a w) i))
      (w * O.gross (q.z h A)) :=
  (u.stock _ _ _ hA).shelf.strip a w hw
    ⟨ha.tick u.sound, (ha.shift u.sound hw.le).tick u.sound, ha.weak⟩

theorem Ready.reports {h A} (hA : q.Post h A m) : q.Report h A m where
  anti _ _ ha hb le := ble_of_incl u.toValid (u.award hA ha hb le)
  kill a ha := ble_of_incl u.toValid ((u.stock _ _ _ hA).kill a ha)
  quote a ha := quote_of_length u.toValid (u.lengths hA ha u.window)
    ((u.stock _ _ _ hA).kill a ha.valid)

end Annual
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
