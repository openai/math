module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Semaphore.Signal
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.InvoicePay

/-!
# Blank pulses and basic approvals

At an anchor, strict rates admitting raw protection (no widening
compatibility needed) clear watchable pulses. This and invoice
approval also supply the basic Orders in open waters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Semaphore Tariff Filter Topology
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}

theorem Semaphore.Sharp.by_fill {p : Lamps M} {m : I → Marker} {X Z : ∀ i, (p i).C}
    {f : ∀ i, Mor (X i) (Z i)}
    {U V : ∀ i, Sb (X i)} {H L : ∀ i, Sb (Z i)}
    (k : Small s p m (fun i => (f i).ker.obj))
    (u : Ble s p m H (fun i => (f i).push (U i)))
    (l : Ble s p m L (fun i => (f i).push (V i))) :
    Sharp s m f U V H L where
  mono := by
    have d := Tendsto.add l k
    rw [zero_add] at d
    refine Ble.tiny_of d (.of_forall fun i => ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right ((Lamp.gap_show _ (f i) ..).trans
      (add_le_add (Lamp.gap_mono _ (Mor.push_le_iff.mpr inf_le_right) _) le_rfl))
      (s.unit_pos m i).le
  epi := Ble.tiny_of u (.of_forall fun i =>
    div_le_div_of_nonneg_right (Lamp.gap_anti _ _ le_sup_right) (s.unit_pos m i).le)

variable [AddCommGroup D] {p : Lamps M} {h : Heading D ι}

structure Outpost (s : Station I) (d : Duplex p D) (h : Heading D ι)
    (B : Kite.Provider M) : Prop extends Anchor s p B where
  rates : d.Rates s h
  protect {x a} : d.zone x a → ∀ c, Protected s B x (d.cut a c)

variable {B : Kite.Provider M} {d : Duplex p D}

theorem Ward.outpost (w : Ward s d h B) : Outpost s d h B :=
  ⟨w.toAnchor,w.rates,w.protect⟩

variable {fee : Entry I D} {Y : I → Tokens} {o : Office M D}

theorem FreePulse.lane (u : FreePulse s fee Y) : Lane s fee Y :=
  ⟨u.blank.1.ge, u.toWordTag, u.usage.toAllowed,
    ⟨u.usage.spare.roleSpare, u.usage.regular⟩⟩

omit [AddCommGroup D] in
theorem Semaphore.Lane.extra (u : Lane s fee Y) : Extra s fee.width Y :=
  ⟨u.allowed,u.use,u.tag.approaches.congr (u.tag.width.mono fun _ e => e.symm)⟩

theorem Outpost.signal (w : Outpost s d h B)
    (u : FreePulse s fee Y) {g : Coins M Y} (k : Patrol s s.Open p g)
    (l : ∀ {x a}, d.zone x a → ∀ c, Watches s x (d.cut a c) g) :
    Signal s d h fee g where
  lane := u.lane
  raises x a z := by rw [u.blank.1,u.blank.2,add_zero,add_zero]; exact z
  pay {x a A m _ _} z k f e v c := by
    have b := k.more w.toAdjusted u.lane.extra (by rw [u.blank.1,add_zero]; exact k.white) f
    rw [u.blank.1,add_zero] at b
    rw [u.blank.2,add_zero]
    exact fee_push k b (w.protect z c).tight w.full g
      (f.disj.mono fun _ h => (deg_union h).symm) e v
  sharp z _ a f e v := by
    have d := l (w.rates.zone z)
    rw [u.blank.2,add_zero]
    exact Sharp.by_fill (k _ _ a.toMark a.use f).1
      (d false _ _ a.toMark a.use f _ _ e v)
      (d true _ _ a.toMark a.use f _ _ e v)

theorem Outpost.patrol (w : Outpost s o.duo h B)
    (u : FreePulse s fee Y) (f : Pulse M Y) (k : Patrol s s.Open o.lamp (Pulse.coin f o.toViewer))
    (l : ∀ {x a}, o.duo.zone x a → ∀ c, Watches s x (o.duo.cut a c) (Pulse.coin f o.toViewer)) :
    (o.orders s s.Open h).Pulses s.U fee f :=
  (w.signal u k l).pulses f w.full

theorem Ward.basis_week (w : Ward s o.duo h B)
    (rc : Reckons s o.lamp) (sales : o.duo.Sales s h)
    (k : ∀ {fee Y} (g : Pulse M Y), FreePulse s fee Y →
      Vacant s o.lamp (Pulse.coin g o.toViewer) → (o.orders s s.Open h).Pulses s.U fee g) :
    basis s h o ≤ o.orders s s.Open h where
  motion _ _ hb := by
    cases hb with
    | pulse g q u v e => exact k g u v q e
  fired _ _ _ a := w.invoice_basis rc sales a
  apart _ := False.elim

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
