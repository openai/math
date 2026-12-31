module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Round.Partition
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Wired


/-!
# Calibrated entries
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]

namespace Round
open Sum Classical MatrixVolume

variable {C : Coin T (Sides T.M)} (r : Round C)

abbrev priceSheet : Sq T.M.n (r.m.rows ⊕ T.M.Layers r.w.pos) :=
  T.M.strip ((meter T).badgeSheet r.m r.f r.σ C.extra)

variable (h : C.Calibrated)
include h

private lemma signal (i) (j) (k) :
    r.frame.crossing none (.inr (i,j)) k = T.M.active r.f k (layer (i,j)) := by
  rw [active_eq,fresh_crossing,h.tip]

private lemma fresh_width (i) (j) :
    r.frame.width (r.fresh (i,j)) = desired r.σ C.extra i j := by
  change (C.pin j).k - r.frame.spent _ = _
  rw [fresh_spent,h.amount,h.cost,desired]
  split <;> ring

private lemma at_new (x y) :
    r.frame.chart none (r.fresh x) (r.fresh y) =
      r.priceSheet (inr (layer x)) (inr (layer y)) := by
  change _ = (T.M.wired r.σ C.extra (layer x) (layer y)).val
  by_cases e : x = y
  · subst y
    obtain ⟨i,j⟩ := x
    rw [Frame.center,fresh_width r h,wired_center]
    rfl
  rw [Frame.off _ _ (by simpa [fresh]), wired_off _ _ e]
  change (T.coord (r.thread y x)).val = _
  rw [thread]
  by_cases n : x.1 = y.1
  · rw [ite_eq_left n,ite_eq_left n.symm,h.near (fun a ↦ e (Prod.ext n a))]
  rw [ite_eq_right n,ite_eq_right (Ne.symm n),
    show r.σ y.1 = x.1 ↔ r.σ x.1 = y.1 from r.inv.eq_iff.trans eq_comm]
  split <;> simp [h.far]

def positions : r.rows ≃ r.m.rows ⊕ T.M.Layers r.w.pos :=
  (Equiv.sumAssoc ..).symm.trans (.sumCongr (.refl _) layer)

lemma match_entry (j k) :
    r.frame.chart none j k = r.priceSheet (r.positions j) (r.positions k) := by
  have g (j k) :
      r.frame.chart none (r.old j) (r.old k) = r.priceSheet (inl j) (inl k) := by
    rw [old_entry, ← entry]; rfl
  rcases j with j|j|⟨i,j⟩ <;> rcases k with k|k|⟨l,k⟩
  · exact g (inl j) (inl k)
  · exact g (inl j) (inr k)
  · rw [Frame.off _ _ (by simp), Frame.side,r.signal h]; rfl
  · exact g (inr j) (inl k)
  · exact g (inr j) (inr k)
  · rw [Frame.off _ _ (by simp), Frame.side]
    change (T.coord 0).val = _
    rw [T.coord_zero]; rfl
  · rw [Frame.off _ _ (by simp), Frame.side,r.signal h]; rfl
  · rw [Frame.off _ _ (by simp), Frame.side]
    change (T.coord 0).val = (star (0 : T.M.Mat)).val
    rw [T.coord_zero, star_zero]
  · exact r.at_new h (i,j) (l,k)

omit h in
lemma match_flags (j) :
    r.frame.flags j = Sum.elim ((meter T).flags r.m) (fun _ ↦ false) (r.positions j) := by
  rcases j with j|j|⟨i,j⟩
  · rfl
  · rfl
  · exact C.false_pin j

end Round
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
