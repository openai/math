module

public import OAI.NumberTheory.ShaFiniteness.Ops.SpinGrading
public import OAI.NumberTheory.ShaFiniteness.Ops.Stable

/-!
# Bin masks

Arbitrary unions of whole bins lift to cheap cuts mixing exactly with
survivor levels. Levels of the twisting price are graded to masks;
taking complementary masks verifies stability.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Model.Spin
open OAI.NumberTheory.HeckeWeil.AR Ops OAI.NumberTheory.RankCircuits Filter Topology Pack
variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    {S : Model D} {e : ℕ ↪ ℕ} {p q : Nat.Primes}
variable [PriceTheory]
    {Q : VPlace D.K q → S.State} {H : S.states}
    (s : S.Spin e p Q H)

def Mask (Y : s.Family) : Prop :=
  ∀ n j, Y n j = (s.t n).lo j ∨ Y n j = (s.t n).hi j

lemma Mask.lower {s : S.Spin e p Q H} {Y} (h : s.Mask Y) : s.Lower Y 0 where
  lo n j := (h n j).elim (fun e => e.ge) (fun e => e.symm ▸ (s.t n).P.lo_le_hi j)
  hi n j := (h n j).elim (fun e => e.symm ▸ (s.t n).P.lo_le_hi j) (fun e => e.le)
  nice n j := by
    rcases h n j with l|r
    · exact l ▸ ((s.t n).silent_lo j).nice
    · exact r ▸ ((s.t n).silent_hi j).nice
  bound := by
    have t := s.mesh.neg.mul_const (len (⊤ : S.states))
    rw [neg_zero, zero_mul] at t
    refine ⟨_, t, fun n => ?_⟩
    rw [← (s.t n).P.sum_mass, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (s.t n).mask_le_score _ _ (h n j)

lemma masks (r : ℝ) :
    ∃ (x : ℕ → S.states) (Y : s.Family), Tendsto x atTop (𝓝 (cut (S.price Q) r)) ∧
      s.Mask Y ∧ s.seq x ⊓ Y = (fun n => (s.t n).lo) ∧
      s.seq x ⊔ Y = (fun n => (s.t n).hi) := by
  obtain ⟨b,t⟩ := Paving.exists_boundary _ s.upper r
  refine ⟨_, fun n j =>
    if j ∈ (s.t n).P.tail (b n) then (s.t n).lo j else (s.t n).hi j, t, ?_, ?_, ?_⟩
  · intro n j
    dsimp only
    split
    · exact .inl rfl
    · exact .inr rfl
  · funext n j
    rw [Pi.inf_apply, Pi.inf_apply, seq, Turn.gr, (s.t n).P.gr_chain]
    split
    · exact inf_eq_right.mpr ((s.t n).P.lo_le_hi j)
    · exact inf_eq_left.mpr ((s.t n).P.lo_le_hi j)
  · funext n j
    rw [Pi.sup_apply, Pi.sup_apply, seq, Turn.gr, (s.t n).P.gr_chain]
    split
    · exact sup_eq_left.mpr ((s.t n).P.lo_le_hi j)
    · exact sup_eq_right.mpr ((s.t n).P.lo_le_hi j)

namespace Duo
variable {s} {M : Menu} (d : s.Duo M) (i : Bool)

lemma mix {Y} (h : s.Mask Y) {a} (ha : S.meter.Level (Set.range e) a) :
    len ((d.g i a).val ⊓ d.lift i Y) = len (d.g i a) * len (d.lift i Y) := by
  have hy := h.lower.toInside
  have hx : s.Inside (s.flat a) := s.inside _
  rw [d.len_level i ha, mul_comm]
  change len (d.lift i (s.flat a) ⊓ _) = _
  apply mul_left_cancel₀ (s.pos i).ne'
  rw [← d.lift_inf i hx hy, ← mul_assoc]
  refine tendsto_nhds_unique (d.len_lift i (hx.inf hy))
    (((d.len_lift i hy).mul_const (len a)).congr (fun n => ?_))
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Pi.inf_apply, Pi.inf_apply]
  rcases h n j with l|r
  · rw [l, inf_eq_right.mpr (hx.lo n j), sub_self, zero_mul]
  · rw [r, inf_eq_left.mpr (hx.hi n j)]
    have k := (s.t n).mass_level j ha
    rw [Paving.mass, Paving.mass, Paving.gr_top] at k
    exact k.symm

lemma stable : d.grading.Stable M (S.price Q) H where
  menu j := (d.menu j).ge
  fees := d.fees
  split := d.split
  mask j r := by
    obtain ⟨x,Y,t,h,inf,sup⟩ := s.masks r
    refine ⟨⟨_,(d.nice_lift j h.lower).mem_states⟩, ?_, d.cheap_lift j h.lower,
      fun _ ha => d.mix j h ha⟩
    refine ⟨disjoint_iff.mpr (Subtype.ext ?_), codisjoint_iff.mpr (Subtype.ext ?_)⟩
    · change (d.g j _).val ⊓ d.lift j Y = ⊥
      rw [← d.lift_seq j t, ← d.lift_inf j (s.inside x) h.lower.toInside, inf, d.lift_lo]
    · change (d.g j _).val ⊔ d.lift j Y = ⊤
      rw [← d.lift_seq j t, ← d.lift_sup j (s.inside x) h.lower.toInside, sup, d.lift_hi]

end Duo
end OAI.NumberTheory.ShaFiniteness.Model.Spin
