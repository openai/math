module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Carve

/-! # High twins -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac

private theorem gap_le_zero {B : Bench} (p : Lamp B) {X : p.C} {U V : Sb X} (h : U ≤ V) :
    p.gap U V = 0 := by
  have z : V.proj.push U = ⊥ := by
    apply le_bot_iff.mp
    rwa [Mor.push_le_iff,Mor.pull_bot,Sb.ker_proj]
  rw [Lamp.gap_def,z]
  apply p.film.isZero
  apply (⊥ : Sb V.quot).incl_monic.cancel.mp
  rw [Mor.aid_seq,Mor.zero_seq, ←Mor.seq_aid ((⊥ : Sb V.quot).incl), ←Mor.range_le_ker_iff,
    Sb.range_incl]
  exact bot_le

variable {I : Type} {M : Machine I} {p : Lamps M}
variable {s : Station I} {P Q R : Plate p}

theorem Below.of_le (h : ∀ i A, P.cut i A ≤ Q.cut i A) : Below s P Q :=
  .of_forall fun _ _ _ _ => by
    apply tendsto_const_nhds.congr
    intro i
    rw [show (p i).ν _ = 0 from gap_le_zero (p i) (h i _)]
    simp

theorem Below.trans (h : Below s P Q) (k : Below s Q R) : Below s P R := by
  filter_upwards [h,k] with w a b A m ha
  let g := fun P Q : Plate p => fun i =>
    (p i).gap (P.cut i (A i)) (Q.cut i (A i)) / s.unit m i
  have pos : ∀ i, 0 ≤ s.unit m i := fun i => ((s.s i).unit_pos _).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := g P Q + g Q R) ?_ ?_ ?_
  · exact add_zero (0 : ℝ) ▸ (Tendsto.add (a A m ha) (b A m ha))
  · exact fun i => div_nonneg ((p i).gap_nonneg ..) (pos i)
  · intro i
    dsimp only [g, Pi.add_apply]
    rw [← add_div]
    exact div_le_div_of_nonneg_right ((p i).gap_triangle ..) (pos i)

theorem Twin.refl (P : Plate p) : Twin s P P :=
  let h := Below.of_le (P := P) (s := s) (Q := P) (fun _ _ => le_rfl)
  ⟨h,h⟩

theorem Twin.symm (h : Twin s P Q) : Twin s Q P := ⟨h.2,h.1⟩

theorem Twin.trans (h : Twin s P Q) (k : Twin s Q R) : Twin s P R :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
