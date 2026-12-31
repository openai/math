module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.PowerRetract
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! Finite columns generate a right whiskered cut. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Bright
open scoped Ac

private lemma sum_push_le {C : Ac} [Abel C] {X Y : C}
    {S : Sb X} {T : Sb Y} {ι : Type} [Fintype ι] {f : ι → Mor X Y}
    (h : ∀ j, (f j).push S ≤ T) :
    (∑ j, f j).push S ≤ T := by
  have iff (g : Mor X Y) : g.push S ≤ T ↔ (S.incl ≫ₐ g) ≫ₐ T.proj = 0 := by
    rw [← Mor.range_le_ker_iff, Sb.ker_proj, Mor.range_seq, Sb.range_incl]
  rw [iff, Mor.seq_sum, Mor.sum_seq]
  exact Finset.sum_eq_zero fun j _ => (iff _).mp (h j)

variable {B : Bench} {p : Lamp B} {X Y Z : B.N} (g : p.Bright)
include g

private lemma commute_wr {f : B.Arr X X} {k : B.Arr Y Z} (h : B.A.Commute f k) :
    (p.eye.map (B.A.wl X k)).push (p.wr (p.eye.map f).range Y) ≤
      p.wr (p.eye.map f).range Z := by
  rw [g.wr_range_map, g.wr_range_map, ← Mor.range_seq, ← Bench.Eye.map_seq, h,
    Bench.Eye.map_seq, Mor.range_seq]
  apply Mor.push_le_range

private lemma sprig_unit (S : p.Cut X) :
    (p.eye.map (B.F.map (tRUnit X).inv)).push S = p.wr S (tUnit _) := by
  rw [Bench.Eye.map_passive]
  conv_lhs => rw [← g.wr_unit S]
  rw [← Mor.seq_push, ← AF.map_seq]
  simp

lemma sprig (S : p.Cut X) {n : ℕ} (h : B.rank Y ≤ n) :
    ∃ k : Fin n → B.Arr (tUnit _) Y,
      p.wr S Y = Finset.univ.sup fun j =>
        (p.eye.map (B.F.map (tRUnit X).inv ≫ₐ B.A.wl X (k j))).push S := by
  obtain ⟨f,rfl⟩ := g.rich.range S
  obtain ⟨r, hr, hf⟩ := B.s.exists_tiny f
  obtain ⟨l, k, hlk, hl, hk⟩ := B.power_retract (B.S.bank_top.sdiff hr) h
  refine ⟨k, ?_⟩
  simp only [Bench.Eye.map_seq, Mor.seq_push, g.sprig_unit]
  apply le_antisymm
  · have e : ∑ j, (p.eye.map (B.A.wl X (l j)) ≫ₐ p.eye.map (B.A.wl X (k j))) =
        aid _ := by
      simp_rw [← Bench.Eye.map_seq, ← Active.wl_seq]
      unfold Bench.Eye.map
      rw [← AF.map_sum]
      change p.eye.view.map (∑ j, B.A.wlHom X _ _ (l j ≫ₐ k j)) = _
      rw [← map_sum, hlk]
      change p.eye.view.map (B.A.wl _ _) = _
      rw [Active.wl_aid, AF.map_aid]
      rfl
    refine (Mor.aid_push _).symm.trans_le ?_
    rw [← e]
    refine sum_push_le fun j => le_trans ?_ (Finset.le_sup (Finset.mem_univ j))
    rw [Mor.seq_push]
    exact Mor.push_mono _ (g.commute_wr (hf.commute (hl j) disjoint_sdiff_self_right))
  · exact Finset.sup_le fun j _ => g.commute_wr (hf.commute (hk j) disjoint_sdiff_self_right)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Bright
