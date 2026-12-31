module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Round.Match
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.TierProof.Flatten

/-!
# Badge rank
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

omit [Ready t] [Serre.Available] in
lemma perm {ι κ : Type} [Fintype ι] (e : ι ≃ κ) {p : ι → Bool} {q : κ → Bool}
    (same : ∀ i, p i = q (e i))
    {D : Sq T.M.n ι} {E : Sq T.M.n κ} (h : Herm T.M.A D)
    (eq : ∀ i j, D i j = E (e i) (e j)) :
    T.V.mix T.a p D = T.V.mix T.a q E := by
  unfold Volume.mix
  refine congrArg (limUnder _) (funext fun n ↦ ?_)
  have l i : counts p n i = counts q n (e i) := by simp [counts,same]
  let f : Copies (counts p n) ≃ Copies (counts q n) :=
    .sigmaCongr e (fun i ↦ finCongr (l i))
  rw [← T.laws.perm f.symm (TierProof.herm_leaves h ..)]
  apply congrArg
  ext i j : 1
  obtain ⟨i,rfl⟩ := f.surjective i
  obtain ⟨j,rfl⟩ := f.surjective j
  have fst : ∀ i, (f i).1 = e i.1 := fun _ ↦ rfl
  simp [leaves,MatrixVolume.base,Matrix.diagonal_apply,Matrix.one_apply,fst,eq,l]

lemma rank (h : C.Calibrated) :
    rk r.result =
      (meter T).bonuses r.m.pins * C.badge.scale ^ Fintype.card r.w.pos *
        (meter T).V.mix T.M.a (Sum.elim ((meter T).flags r.m) (fun _ ↦ false)) r.priceSheet :=
  r.measure.trans (congrArg (_ * ·)
    (perm r.positions r.match_flags (r.frame.chart_herm _) (r.match_entry h)))

end Round
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
