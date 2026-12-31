module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Margin
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Ribbon
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Reel

/-! Resonance: a test cost is transported by an iso of the Wheel. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT LongBridge
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {g : Fog I} {d : Dial g}
variable {X Y : g.world} {L : BL (d.roll X)} {R : BL (d.roll Y)}

/-- Same base price, also same clipping. -/
structure Echo {Λ Γ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
    [Lattice Γ] [Ranked Γ] [BT Γ] (M L : Λ) (N R : Γ) : Prop where
  price : gap M L = gap N R
  cut {x} : 0 ≤ x → clip M L x = clip N R x

private lemma slot (hx : d.Flat X) {Z : g.world} {f : Mor X Z} (epi : f.Epic)
    (k : f.ker = d.get L) :
    ENNReal.ofReal (gap (BL.base _) L) = fee g Z := by
  rw [hx.gap_fee le_rfl,Dial.get_base]
  let top : Sb X := ⊤
  have full : top.incl.Epic := by rw [Mor.epic_iff_range, Sb.range_incl]
  obtain ⟨i⟩ := defect_iso top _ (full.seq epi) (by rw [Mor.ker_seq,k])
  exact (fee_iso g i).symm

variable (hx : d.Flat X) (hy : d.Flat Y) {f : Mor X Y}
include hx hy

private lemma price (e : f.Epic) (pull : f.pull (d.get R) = d.get L) :
    gap (BL.base _) L = gap (BL.base _) R := by
  apply (ENNReal.ofReal_eq_ofReal_iff (gap_nonneg ..) (gap_nonneg ..)).mp
  rw [slot hy (Sb.proj_epic _) (Sb.ker_proj _)]
  exact slot hx (e.seq (Sb.proj_epic _)) (by rw [Mor.ker_seq,Sb.ker_proj,pull])

lemma echo_epi (e : f.Epic) (pull : f.pull (d.get R) = d.get L) :
    Echo (BL.base _) L (BL.base _) R where
  price := price hx hy e pull
  cut {x} h := by
    rw [clip, clip, lower_eq_shift _ h,lower_eq_shift _ h,price hx hy e pull,
      ← gap_shift_right, ← gap_shift_right]
    congr 1
    apply price hx hy e
    change f.pull (d.get (R.move x)) = d.get (L.move x)
    rw [d.get_move h,d.get_move h,← pull,← Mor.seq_pull,← d.natural,Mor.seq_pull]

lemma echo_iso (i : f.IsIso) (push : f.push (d.get L) = d.get R) :
    Echo (BL.base _) L (BL.base _) R :=
  echo_epi hx hy i.epic (by rw [← push,i.monic.pull_push])

omit hx hy [Serre.Available] in
lemma Echo.spark {Λ Γ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
    [Lattice Γ] [Ranked Γ] [BT Γ] {M L : Λ} {N R : Γ} {c : ℝ}
    (e : Echo M L N R) : Spark M L c ↔ Spark N R c := by
  unfold Spark
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx,h.trans_eq (e.cut hx.le)⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx,h.trans_eq (e.cut hx.le).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
