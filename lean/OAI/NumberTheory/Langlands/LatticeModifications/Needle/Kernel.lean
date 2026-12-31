module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Toll
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Plate: split passive solutions attaining literal nullity
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {B : Bench} {H : Heart} {e : B.Eye H}
  {X Y X' Y' : B.N} {f : Mor X Y} {s : Slice X}

structure Plate (e : B.Eye H) (f : Mor X Y) (s : Slice X) : Prop where
  split : s.Split
  kills : s.up ≫ₐ f = 0
  rank : B.rank s.v = e.toll.loss f

def Plated (e : B.Eye H) (f : Mor X Y) : Prop := ∃ s, Plate e f s

lemma faithful_tariff (e : B.Eye H) : e.tariff.Faithful :=
  fun _ h => len_faithful _ _ ((div_eq_zero_iff.mp h).resolve_right e.scale_pos.ne')

lemma toll_loss (e : B.Eye H) (f : Mor X Y) :
    e.toll.loss f = e.tariff.sb (e.eval.map f).ker := by
  unfold Supply.Cost.loss
  change B.rank X - e.tariff.rk (e.eval.map f) = _
  rw [← e.tariff_eval, ← e.tariff.ker_add_rk (e.eval.map f)]
  exact add_sub_cancel_right ..

lemma loss_whisk (e : B.Eye H) (f : Mor X Y) (Z : B.N) :
    e.toll.loss (f ▷ₐ Z) = e.toll.loss f * B.rank Z := by
  change B.rank _ - e.cost (B.F.map _) = (B.rank _ - e.cost (B.F.map _)) * _
  rw [B.rank_tensor, sub_mul, ← e.cost_wr, B.A.wr_passive]

namespace Plate

lemma after (p : Plate e f s) {X' : H.C} (g : Mor X' (e.eval X))
    (h : g ≫ₐ e.eval.map f = 0) :
    g ≫ₐ e.eval.map s.down ≫ₐ e.eval.map s.up = g := by
  have t : e.eval.map s.up ≫ₐ e.eval.map s.down = aid _ := by
    rw [← AF.map_seq,p.split,AF.map_aid]
  have mon : (e.eval.map s.up).Monic := by
    intro a b e'
    simpa only [← Mor.seq_apply,t,Mor.aid_apply] using congrArg (e.eval.map s.down) e'
  have seq : ExactA (e.eval.map s.up) (e.eval.map f) := by
    apply (faithful_tariff e).exact_of_rk_add
    · rw [← AF.map_seq,p.kills,AF.map_zero]
    rw [e.tariff.rk_monic mon,e.tariff_eval,p.rank,toll_loss,e.tariff.ker_add_rk]
  have cut := seq.lift_seq mon g h
  conv => lhs; lhs; rw [← cut]
  rw [Mor.seq_assoc, ← Mor.seq_assoc (e.eval.map s.up),t,Mor.aid_seq,cut]

lemma factor (p : Plate e f s) (faith : e.eval.Faithful) (g : Mor X' X)
    (h : g ≫ₐ f = 0) : g ≫ₐ s.down ≫ₐ s.up = g := by
  apply faith
  rw [AF.map_seq,AF.map_seq]
  apply p.after
  rw [← AF.map_seq,h,AF.map_zero]

end Plate

lemma Plated.whisk (p : Plated e f) (Z : B.N) : Plated e (f ▷ₐ Z) := by
  obtain ⟨s,t,u,r⟩ := p
  refine ⟨s.wr Z, ?_, ?_, ?_⟩
  · unfold Slice.Split at t
    simp [Slice.wr,Slice.Split,tMap_seq_tMap,t]
  · change s.up ▷ₐ Z ≫ₐ _ = 0
    simp [tMap_seq_tMap,u]
  · simp [Slice.wr,r,loss_whisk]

lemma Plated.move {g : Mor X' Y'} (p : Plated e f) (l : IsoA X X') (r : IsoA Y Y')
    (eq : l.hom ≫ₐ g = f ≫ₐ r.hom) : Plated e g := by
  obtain ⟨s,t,u,d⟩ := p
  refine ⟨s.move l, ?_, ?_, ?_⟩
  · simpa [Slice.move,Slice.Split] using t
  · change (s.up ≫ₐ l.hom) ≫ₐ g = 0
    rw [Mor.seq_assoc,eq,← Mor.seq_assoc,u]
    simp
  · change B.rank s.v = _
    rw [d]
    change B.rank X - e.cost (B.F.map f) = B.rank X' - e.cost (B.F.map g)
    rw [B.rank_eq (B.F.iso l),
      ← e.cost_seq_iso _ (B.F.map_isIso r.hom_isIso),← AF.map_seq,
      ← eq,AF.map_seq,e.cost_iso_seq (B.F.map_isIso l.hom_isIso)]

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
