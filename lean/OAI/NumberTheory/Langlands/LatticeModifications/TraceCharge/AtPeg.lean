module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedFil
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedBasic
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

/-! Which translates can meet the bounded piece, on paths with standard return. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open AG Space _root_.OAI.NumberTheory.Langlands.Witt
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E}

open latSpace in
private lemma occupied {j : J p k n σ} {a : ℕ}
    {A : CommAlgCat.{0} k} [Nontrivial A]
    (h : Within a ((translate j).app (std p n E A)) (std p n E _)) :
    j.gauge.Bounded a := by
  obtain ⟨B, _, φ, hφ⟩ := exists_perfect_homeomorph p A
  have b : Nontrivial B := by
    cases subsingleton_or_nontrivial B
    · obtain ⟨x, _⟩ := hφ.surjective (Classical.ofNonempty)
      exact isEmptyElim x
    assumption
  have hb : Within a ((translate j).app (std p n E B)) (std p n E _) := by
    rw [← map_std φ, (translate j).naturality]
    exact h.map (shrinkHom_map _)
  rw [← Lats.pt_std, translateCoords, Lats.within_pt] at hb
  have hb := (Lats.within_ghost_iff
    (Gauge.map (Laurent.map (algebraMap k B)) j.gauge) a).mp hb
  rw [Gauge.Bounded, ← map_inv] at hb
  have hi := (algebraMap k B).injective
  exact ⟨fun e i s => (Laurent.fil_map_iff hi).mp (hb.1 e i s),
      fun e i s => (Laurent.fil_map_iff hi).mp (hb.2 e i s)⟩


open latSpace in
lemma meets {A : CommAlgCat.{0} k} [Nontrivial A] {w : List (Step n E)}
    {j : J p k n σ} {x : marked p k σ w A}
    (h : x.val.tgt = (translate j).app (std p n E A)) (a : ℕ) :
    (marked.piece p k σ w a).mem x ↔ j.gauge.Bounded a := by
  rw [marked.piece_mem, h]
  exact ⟨occupied, within_translate j A⟩

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

