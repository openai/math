module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Firm
public import OAI.NumberTheory.Langlands.AG.GD.Pixel.Narrow
public import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Selected dimension -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Firm
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type} {Y : Deck O σ}
    [ChartDimAPI R.k] {d : ℕ} (v : Y.Firm d)

include v

lemma gravity (x : Y.special.space.Pt) :
    dimCl x ≤ O.count d := by
  have := v.sp.quasiSober
  obtain ⟨y,m,l⟩ := pt_exists_isMin x
  exact (dimCl_le l).trans (v.pure_sp y m).le

lemma whole_pure {s : Y.special.gd.Pixel} (sel : Y.Selects s) :
    PureDim s.space (O.count d) := by
  have := v.sp.quasiSober
  intro x m
  let x' := ptMap s.inc x
  obtain ⟨T,h,mem,e⟩ := sel.whole x' (s.mem x)
  have i := (s.closed_inc v.sp).pt
  let t := h.1.genericPoint
  let g : IsGenericPoint t T := h.1.isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents _ h)
  have z : IsMin t := by
    intro y l
    have := h.2 (isIrreducible_singleton (x := y)).closure (fun _ c =>
      Specializes.mem_closure (l.trans (g.specializes c)))
    exact g.specializes (this (subset_closure (Set.mem_singleton y)))
  rw [← dimCl_of_closedEmbedding i]
  have : t ∈ Set.range (ptMap s.inc) := s.range.symm.subset (e g.mem)
  obtain ⟨y,hy⟩ := this
  have yx : y ≤ x := i.isEmbedding.isInducing.specializes_iff.mp (hy ▸ g.specializes mem)
  have xt : ptMap s.inc x ≤ t := hy ▸ ptMap_mono _ (m yx)
  rw [← v.pure_sp _ z]
  exact (dimCl_le (g.specializes mem)).antisymm (dimCl_le xt)

variable {s : Y.special.gd.Pixel} [NeZero O.level]

lemma HasDim_sel (sel : Y.Selects s) (x : s.space.Pt) (m : IsMin x) :
    HasDim x (S.overhead O.level + d) := by
  rw [←O.count_eq,HasDim,v.whole_pure sel _ m]
  simp

lemma step_dim {H : Sampling.Hasse s d} (P : H.Proper (S.overhead O.level))
    {j : ℕ} (hj : j ≤ d) {x} (h : x ∈ (H.step j).set) :
    dimCl x ≤ (O.count d - j : ℕ) := by
  obtain ⟨y,rfl⟩ := (H.step j).range.symm.subset h
  rw [dimCl_of_closedEmbedding ((H.step j).closed_inc v.sp).pt]
  have l := dim_le_iff.mp (P.dim ⟨j,by omega⟩) y
  have : j ≤ O.count d := hj.trans (Nat.le_add_left ..)
  rw [←O.count_eq, ← Int.ofNat_sub this] at l
  have weigh (m : ℕ) : dimBound m = ((m:ℕ∞) : WithBot ℕ∞) := by simp
  rw [weigh] at l
  exact WithBot.coe_le_coe.mp l

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Firm
