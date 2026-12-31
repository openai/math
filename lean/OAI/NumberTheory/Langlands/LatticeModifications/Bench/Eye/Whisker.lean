module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Slide
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Period pairs whisker
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye

open scoped Ac
variable {B : Bench} {H K : Heart} {u : B.Eye H} {v : B.Eye K}
    {X Y : B.N}

lemma exact_wr {f g : Mor (u.eval X) (u.eval X)} (e : ExactA f g) (Z) :
    ExactA (u.active.wr f Z) (u.active.wr g Z) := by
  apply (len_faithful _).exact_of_rk_add
  · rw [← Active.wr_seq, e.seq_eq_zero, Active.wr_zero]
  · rw [u.rk_wr, u.rk_wr, ← add_mul, (len _).rk_add e,
      u.len_eval, u.len_eval, B.rank_tensor, mul_assoc]

namespace Slide.Valid
variable {s : Slide u v} {r : ℝ} (h : s.Valid r)

include h
lemma epic (X) : (s.down X).Epic :=
  let ⟨_,_,_,_,(c : Ac.CuffPair ..)⟩ := h.supply X ⊤ B.S.bank_top
  c.epic

lemma rk_seq_down (p : B.Arr X X) :
    (len _).rk (v.map p ≫ₐ s.down X) = r * (len _).rk (u.map p) := by
  rw [h.natural, (len _).rk_epic_seq (h.epic _), h.scales.rk_mul]

lemma rk_down (X) :
    (len _).rk (s.down X) = r * (u.scale * B.rank X) := by
  rw [(len _).rk_epic (h.epic _), h.scales.len_mul, u.len_eval]

lemma wr {p d : B.Arr X X} (f : s.Fits p d) (Z) :
    s.Fits (B.A.wr p Z) (B.A.wr d Z) := by
  unfold Fits at *
  refine ⟨?_, ?_, ?_, h.epic _⟩
  · rw [v.map_wr, v.map_wr]
    exact exact_wr f.pd Z
  · rw [v.map_wr, v.map_wr]
    exact exact_wr f.dp Z
  · apply (len_faithful _).exact_of_rk_add
    · rw [← (len_faithful _).rk_eq_zero, h.rk_seq_down, u.map_wr, u.rk_wr,
        ← mul_assoc, ← h.rk_seq_down, f.pq.seq_eq_zero, Length.rk_zero, zero_mul]
    · rw [v.map_wr, v.rk_wr, h.rk_down, v.len_eval, B.rank_tensor, ← mul_assoc u.scale,
        ← mul_assoc r, ← h.rk_down, ← add_mul, (len _).rk_add f.pq, v.len_eval, mul_assoc]

lemma iso {p d : B.Arr X X} (f : s.Fits p d) {p' d' : B.Arr Y Y}
    (i : IsoA (B.F X) (B.F Y))
    (hp : p ≫ₐ i.hom = i.hom ≫ₐ p') (hd : d ≫ₐ i.hom = i.hom ≫ₐ d') :
    s.Fits p' d' := by
  unfold Fits at *
  refine f.of_iso (v.view.iso i) (s.incl.iso (u.view.iso i)) ?_ (h.natural i.hom).symm ?_
  · simpa only [Eye.map_seq] using! congrArg v.map hp
  · simpa only [Eye.map_seq] using! congrArg v.map hd

lemma wl {p d : B.Arr X X} (f : s.Fits p d) (Z) :
    s.Fits (B.A.wl Z p) (B.A.wl Z d) :=
  let i := B.F.iso (tBraid Z X)
  h.iso (h.wr f Z) i.symm (i.inv_hom_seq _).symm (i.inv_hom_seq _).symm

end Slide.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye
