module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Batch
public import OAI.NumberTheory.ShaFiniteness.Assembly.Joint
public import OAI.NumberTheory.ShaAV.SF.Assembly.Geometry
public import OAI.NumberTheory.ShaAV.SF.Assembly.Schedule
public import OAI.NumberTheory.ShaAV.SF.Edge.Interface

/- Modified from ShaFiniteness.Assembly.Identity; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : ParamV} {n k : ℕ}
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace CodeV
variable {s : Site w B} (c : CodeV u k) (T : TensorModel s)
  (q : V → Fin u.d → u.Γ) (e : Fin u.d → ℤ)

/-- Endpoint pairing: ignore y and cancel signal, then scale. -/
lemma endpoint_pair (l : LayoutV u (WordV u n k))
    (hb : ∀ v, Balanced (tagsV (q v) e ∘ l.mark)) (j) :
    pair (T.phi (testRV s q l e)) (c.endpoint s l j) =
      (multiplierV u * normerV u) *
        pair (T.phi (fun v => s.meter.read (tagsV (q v) e ∘ l.mark)))
          (s.meter.read (c.r l j)) := by
  have hD := Finset.disjoint_coe.mpr l.disj.symm
  have hA : T.block.On l.mark.bits (c.base s l j) :=
    T.ch_on ((s.meter.ch_read (c.balanced_r l j) (c.dep_r l j)).dil _)

  have split := T.block.pair_rect hD (T.phi_on (ch_testRV s hb)) (T.block.on_zero _)
    hA (T.ch_on (ch_signalV ..))
  rw [len_signalV, len_zero, pair_zero_left, cadd_zero, mul_zero, zero_mul, add_zero,
    add_zero, add_zero] at split
  rw [endpoint_add, split]
  unfold testRV base
  rw [T.dilate, pair_dil_left (by money), pair_dil_right normer_posV.le,
    mul_assoc]

variable (b : BatchV u n k)

lemma start_read :
    s.meter.read (c.r b.l 0) = s.meter.read (fun x i => (b.packet i).m x) :=
  s.meter.read_congr (c.balanced_r _ _) b.m_bal fun x y => by
    simp [r, pref_zero_iff, b.locs_eq]

lemma stop_read :
    s.meter.read (c.r b.l (Fin.last n)) = s.meter.read (fun x i => (b.packet i).full x) :=
  s.meter.read_congr (c.balanced_r _ _) b.full_bal fun x y => by
    simp [r, pref_last, b.mark]

theorem identity [EdgeCollisionV] (p : PacketV u) :
    pair (T.phi (testRV s q b.l e)) (c.endpoint s b.l (Fin.last n)) -
      pair (T.phi (testRV s q b.l e)) (c.endpoint s b.l 0) =
    (multiplierV u * normerV u) * (n * k * T.digitV q p e) := by
  have ep := c.endpoint_pair T q e b.l (fun _ => b.balanced ..)
  rw [ep, ep, ← mul_sub, stop_read, start_read]
  congr 1
  simp_rw [b.tag_eq]
  rw [T.pair_phi_joint b.bits b.disjoint _ _ (fun _ _ => PacketV.balanced_tag ..)
        (fun _ _ => PacketV.tag_dep ..) (fun _ => Reg.balanced _) (fun _ => Reg.dep _),
    T.pair_phi_joint b.bits b.disjoint _ _ (fun _ _ => PacketV.balanced_tag ..)
        (fun _ _ => PacketV.tag_dep ..) (fun _ => Reg.balanced _) b.m_dep,
    ← Finset.sum_sub_distrib]
  change ∑ i, T.digitV q (b.packet i) e = _
  simp_rw [fun i => EdgeCollisionV.digit_eq T q (b.packet i) p e]
  simp [Step]

end CodeV
end Assembly
end OAI.NumberTheory.ShaFiniteness
