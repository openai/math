module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Energy
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Cell
public import OAI.NumberTheory.Langlands.HeadMean
public import OAI.NumberTheory.Langlands.Score.WidthSupport

/-!
# Splits on earnings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Splits

open scoped Ac
open Finset
variable {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D]
    {I : Type} [Fintype I] {X : I → D}
    {d : Sb (bipro X) → ℝ} {g : ∀ i, Sb (X i) → ℝ} {c : ℝ}

lemma center (h : Splits d g) (μ : ℝ) :
    Splits (center d μ) (fun i => center (g i) μ) := by
  refine h.add (e := fun x => -μ * rk x) (k := fun _ x => -μ * rk x) ⟨?_,?_⟩
  · intro U
    rw [← mul_sum]
    exact le_of_eq (congrArg _ ((len D).sb_prodPi U).symm)
  · intro o U
    rw [← mul_sum]
    exact le_of_eq (congrArg _ ((len D).sum_sb_head U o).symm)

private lemma lhs (F T) :
    earn d F T = (collect d T - T.d2 F ^ 2 / 2) / len D (bipro X) := by
  rw [earn,gross,Score.nd2_sq_eq,Sb.rk_top]
  ring

private lemma rhs (k : ∀ i, Regular (g i) c)
    (F T : ∀ i, Score (Sb (X i))) :
    (∑ i, bipro.share X i * earn (g i) (F i) (T i)) =
    ((∑ i, collect (g i) (T i)) - (∑ i, (T i).d2 (F i) ^ 2) / 2) / len D (bipro X) := by
  rw [sum_div,← sum_sub_distrib, sum_div]
  apply sum_congr rfl
  intro i _
  rw [bipro.share, div_mul_eq_mul_div, ← (k i).mass_earn, Sb.rk_top]

lemma grade (h : Splits d g) (r : Regular d c) (k : ∀ i, Regular (g i) c)
    {F T : Score (Sb (bipro X))} (hf : F.L2) (ht : T.L2)
    (o : LinearOrder I) :
    earn d F T ≤ ∑ i, bipro.share X i * earn (g i) (F.head o i) (T.head o i) := by
  rw [lhs,rhs k]
  refine div_le_div_of_nonneg_right (sub_le_sub ?_
    (by gcongr; exact Score.sum_d2_head_sq_le ht hf o)) ((len D).nonneg _)
  refine (r.ticket ht.l1).le
    (Ticket.sum fun i => (k i).ticket (ht.head o i).l1) h.top (fun t => ?_)
  simp only [Score.ge_head]
  exact h.le_grade _ _

lemma direct (h : Splits d g) (r : Regular d c) (k : ∀ i, Regular (g i) c)
    {F T : ∀ i, Score (Sb (X i))} (hf : ∀ i, (F i).L2) (ht : ∀ i, (T i).L2) :
    (∑ i, bipro.share X i * earn (g i) (F i) (T i)) ≤
      earn d (Score.direct F) (Score.direct T) := by
  rw [rhs k, lhs, Score.d2_direct_sq ht hf]
  refine div_le_div_of_nonneg_right (sub_le_sub ?_ le_rfl) ((len D).nonneg _)
  refine (Ticket.sum fun i => (k i).ticket (ht i).l1).le
    (r.ticket ((Score.l2_direct T).mpr ht).l1) h.top.symm (fun t => ?_)
  rw [Score.ge_direct]
  exact h.sum_le _

lemma best_direct (h : Splits d g) (r : Regular d c) (k : ∀ i, Regular (g i) c)
    {F : ∀ i, Score (Sb (X i))} {a b} (hf : ∀ i, (F i).InRange a b) :
    (∑ i, bipro.share X i * best (g i) (F i)) ≤ best d (Score.direct F) := by
  have t := fun i => ((k i).bounded_plan (hf i).bounded).l2
  exact (h.direct r k (fun i => (hf i).l2) t).trans
    (r.earn_le ((Score.inRange_direct F).mpr hf).bounded ((Score.l2_direct _).mpr t))

lemma calm (h : Splits d g) (r : Regular d c) (k : ∀ i, Regular (g i) c)
    {μ V} (hv : 0 ≤ V) (b : ∀ i, Calm (g i) μ V) :
    Calm d μ V := by
  refine ⟨?_, fun T ht => ?_⟩
  · rw [h.top]
    simp only [(b _).mean, ← mul_sum, Sb.rk_top]
    rw [(len D).apply_bipro]
  let o : LinearOrder I := WellOrderingRel.isWellOrder.linearOrder
  have z (i) : (0 : Score (Sb (bipro X))).head o i = 0 := by
    rw [← Score.direct_zero,Score.head_direct]
  apply ((h.center μ).grade (r.center μ) (fun i => (k i).center μ) Score.bounded_zero.l2 ht o).trans
  apply le_trans _ (mul_le_of_le_one_left (by positivity) (bipro.sum_share_le_one X))
  rw [sum_mul]
  refine sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (bipro.share_nonneg X i))
  rw [z]
  exact (b i).bound _ (ht.head o i)

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Splits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block
open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {I K : Type} [Fintype I] [Fintype K]
    {X : Block W f I} {Y : Block W f K}
    {R : ℝ} {d : I → M → ℝ} {g : K → M → ℝ}
variable {S : Type} [Finite S]

lemma Steady.sum {X : S → Block W f I} {μ V : ℝ} (hv : 0 ≤ V)
    (hs : (sum X).Fair d R) (h : ∀ s, (X s).Steady d R μ V) :
    (sum X).Steady d R μ V := by
  let := Fintype.ofFinite S
  refine ⟨hs,hv,fun Z => ?_⟩
  let e := distrib X hs.good Z
  have l := (hs.pad Z).move e (g := d) (fun _ => rfl)
  exact (hs.pad Z).calm e (fun _ => rfl)
    ((l.fees_splits (fun s => ((h s).pad Z).toFair)).calm l.regular
      (fun s => ((h s).pad Z).regular) hv (fun s => (h s).padded Z))

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block
