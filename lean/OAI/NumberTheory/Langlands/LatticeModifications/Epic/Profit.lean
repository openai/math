module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Mineral

/-! Formulate Gilt purely in terms of reach. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic

open Mirror Pillar Filter
open scoped Ac

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [∀ i, LengthComplete (C i)] {X : I → Type} {S : Type*} {c : Capsule C X}
  {U : UFrame I} {g : I → Gear} {B : ∀ i, (g i).N}
  {σ : Type}

namespace Mine

section
variable {s : Mine c S} {W : I → ℝ} {a : S → ℝ} {r t : ℝ}

lemma Reaches.mono (h : s.Reaches U W a r) (le : t ≤ r) :
    s.Reaches U W a t := by
  intro ε he
  obtain ⟨n,b,hb,w⟩ := h ε he
  refine ⟨n,b,hb,?_⟩
  filter_upwards [w] with i hi
  obtain ⟨l,m,k,p⟩ := hi
  exact ⟨l,m,k,(mul_le_mul_of_nonneg_right (sub_le_sub_right le _) (c.unit_pos i).le).trans p⟩

lemma reaches_of_eps (h : ∀ ε > 0, s.Reaches U W a (r-ε)) :
    s.Reaches U W a r := by
  intro ε he
  rw [show r-ε = r-ε/2-ε/2 by ring]
  exact h _ (half_pos he) _ (half_pos he)
lemma Price.reaches_iff (p : s.Price U W a t) :
    s.Reaches U W a r ↔ r ≤ t := by
  obtain ⟨⟨_,k,l⟩,b⟩ := p
  exact ⟨fun h => h.le k l,b.mono⟩

end

structure Profit (U : UFrame I) (W : I → ℝ) (O : Orchard σ)
    (x : σ → ℝ) (s : Mine c O.S) : Prop where
  pay {a r} : O.Valid a → Admits U W a → O.weak x a →
    (s.Reaches U W a r ↔ r ≤ O.pay x a)
  leak {a b t r} : O.Valid a → Admits U W a → O.Valid b → Admits U W b →
    O.leak x a b t → s.Reaches U W b r → s.Reaches U W a (r-t)

end Mine

namespace Shipment

variable (m : Shipment g B c)
    {O : Orchard σ} {x : σ → ℝ} (s : Mine c O.S)

lemma profit (h : (m.crate s.store U).Gilt O x) :
    s.Profit U (depth g) O x where
  pay _ a w := by
    rw [(m.price_mine s h.healthy a).reaches_iff,h.pay ((m.room_iff s).mpr a) w]
  leak va a vb b l := by
    rw [(m.price_mine s h.healthy a).reaches_iff,(m.price_mine s h.healthy b).reaches_iff]
    have := h.leak ((m.room_iff s).mpr a) ((m.room_iff s).mpr b) va vb l
    intro h
    linarith only [this,h]

lemma gilt (so : O.Sound) (w : O.wide x) (hc : (m.crate s.store U).Healthy)
    (h : s.Profit U (depth g) O x) : (m.crate s.store U).Gilt O x where
  healthy := hc
  wide := w
  pay ra weak := by
    have a := (m.room_iff s).mp ra
    have p := m.price_mine s hc a
    have k := fun {r} => h.pay (r := r) ⟨so.mem weak,fun _ => ra.1⟩ a weak
    exact le_antisymm (k.mp p.reaches) (p.reaches_iff.mp (k.mpr le_rfl))
  leak ra rb va vb l := by
    have a := (m.room_iff s).mp ra
    have b := (m.room_iff s).mp rb
    exact sub_le_comm.mp ((m.price_mine s hc a).reaches_iff.mp
      (h.leak va a vb b l (m.price_mine s hc b).reaches))

lemma to_mineral [U.CI] (so : O.Sound) (fr : O.Free) (l : Legit U c s.store)
    (h : (m.crate s.store U).Gilt O x) :
    m.Mineral U O x s.store where
  gilt := h
  salary K pk := by
    apply m.special s.store l pk
    intro t ht
    have e : addC (0 : O.Fee) t = fun _ => t := funext fun _ => zero_add _
    have w := fr h.wide
    rw [h.pay (Crate.deep_room ht) (e ▸ so.weak_shift w t),← e,
      so.pay_shift (so.mem w),so.pay_zero, zero_add]

end Shipment
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
