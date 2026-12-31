module

public import OAI.NumberTheory.Langlands.Rack.CellSigned
import OAI.NumberTheory.Langlands.Rack.TransferAPI
import OAI.NumberTheory.Langlands.HasBound.Bounded
import OAI.Combinatorics.Langlands.GapSup

/-!
# Comparisons with fees

After paying for a restriction with quotient valuation, or for
a meet with join valuation, one can continue positive comparisons.
Fees in total units each pay once (use trees).

Key: track the failure of `x(center) ≤ transfer(x)` through gap.
For restrictions/meet bound *reverse* gap by contraction, then
translate back using rank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac NNReal
open LForm

universe u v
variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  {P Q R : FG C} {L : LForm P} {M : LForm Q} {A B : Row (FB C)}

namespace Rack

variable [FBComplement C] [LMS.CompletionTheory.{u}]
  {Ω : Type v} {J : JensenTest Ω} {p : Panel J (FB.system C)} {i : Side}
  {x : Ω → Cell L} {y : Ω → Cell M}
  {u : Ω → FB.system C A} {v : Ω → FB.system C B}

variable {g : Gens (FB.system C) Ω} {x' : Ω → Cell L}
  {d d' : ℝ}

/-- The center performs positively to within allowance `d`. -/
def CellPaid (J : JensenTest Ω) (g : Gens (FB.system C) Ω) (x : Ω → Cell L) (d : ℝ) : Prop :=
  ∀ p : Panel J (FB.system C), g ≤ p.m →
    HasBound x ∧ gap (x J.center) (p.T.cell L x) ≤ d

lemma CellSigned.paid (hx : CellSigned J g .pos x) : CellPaid J g x 0 :=
  fun p h => ⟨(hx p h).run.bounded, gap_nonpos.mpr (hx p h).run.le⟩

namespace CellPaid

open Combinatorics.Langlands Geometry.Langlands

lemma mono (hx : CellPaid J g x d) (h : d ≤ d') : CellPaid J g x d' :=
  fun p k => ⟨(hx p k).1, (hx p k).2.trans h⟩

lemma shift (hx : CellPaid J g x d) {f} (hf : f ∈ J.h) :
    CellPaid J g (fun t => BT.shift (x t) (f t)) d := by
  intro p h
  obtain ⟨b,e⟩ := hx p h
  refine ⟨b.btShift (J.bounded hf), ?_⟩
  simpa only [(p.T.cell L).map_shift b hf, gap_shift_shift] using e

lemma sum (hx : CellPaid J g x d) (hy : CellPaid J g y d') :
    CellPaid J g (fun t => Cell.sum (x t) (y t)) (d + d') := by
  intro p h
  obtain ⟨b,e⟩ := hx p h
  obtain ⟨c,f⟩ := hy p h
  refine ⟨(b.prodMk c).afterLip Cell.lip_sum, ?_⟩
  rw [p.T.cell_sum b c, Cell.gap_sum]
  exact add_le_add e f

lemma reframe (hx : CellPaid J g x d) (e : IsoA P Q) :
    CellPaid J g (fun t => Cell.reframe e (x t)) d := by
  intro p h
  obtain ⟨b,k⟩ := hx p h
  refine ⟨b.afterLip (Cell.isometry_reframe e).lipschitzWith, ?_⟩
  rw [p.T.cell_reframe e b, Cell.gap_reframe]
  exact k

lemma rebase (hx : CellPaid J g x d) {N : LForm P} (s : EBT.Same (Finish.mk L) (Finish.mk N)) :
    CellPaid J g (fun t => EBT.Cell.rebase s (x t)) d := by
  intro p h
  obtain ⟨b,k⟩ := hx p h
  refine ⟨b.afterLip (EBT.Cell.isometry_rebase s).lipschitzWith, ?_⟩
  rw [p.T.cell_rebase s b, EBT.Cell.gap_rebase]
  exact k

lemma project (hx : CellPaid J g x d) {f : Mor P Q} (hf : f.Epic) :
    CellPaid J g (fun t => Cell.project hf (x t)) d := by
  intro p h
  obtain ⟨b,k⟩ := hx p h
  refine ⟨b.afterLip (Cell.lip_project hf), ?_⟩

  refine (gap_anti_right (p.T.le_cell_project hf b) _).trans (le_trans ?_ k)
  rw [EBT.Cell.gap_eq, EBT.Cell.gap_eq]
  exact ENNReal.toReal_mono (EBT.Cell.finite _ _) (CForm.egap_project hf ..)

lemma sup (hx : CellPaid J g x d) (hx' : CellPaid J g x' d') :
    CellPaid J g (fun t => x t ⊔ x' t) (d + d') := by
  intro p h
  obtain ⟨b,e⟩ := hx p h
  obtain ⟨c,f⟩ := hx' p h
  have s := b.btSup c
  have k := sup_le ((p.T.cell L).mono b s (fun _ => le_sup_left))
    ((p.T.cell L).mono c s (fun _ => le_sup_right))
  exact ⟨s, (gap_anti_right k _).trans ((gap_sup₂ ..).trans (add_le_add e f))⟩

private lemma reverse (p : Panel J (FB.system C)) (b : HasBound x) :
    gap (x J.center) (p.T.cell L x) =
    gap (p.T.cell L x) (x J.center) + rk (x J.center) - J.source (fun t => rk (x t)) := by
  rw [← (p.T.cell L).rank b, gap, gap, inf_comm]
  ring

lemma restrict (hx : CellPaid J g x d) {f : Mor Q P} {k : Mor P R} (s : ShortExactA f k) :
    CellPaid J g (fun t => Cell.restrict s.monic (x t))
      (d + (J.source (fun t => rk (Cell.project s.epic (x t))) -
        rk (Cell.project s.epic (x J.center)))) := by
  intro p h
  obtain ⟨b,e⟩ := hx p h
  have c := b.afterLip (Cell.lip_restrict s.monic)
  refine ⟨c, ?_⟩
  rw [reverse p c]
  rw [reverse p b, J.source.congr (fun t => Cell.rk_restrict_project s (x t)), Mean.add,
    Cell.rk_restrict_project s] at e
  have r :
      gap (p.T.cell _ (fun t => Cell.restrict s.monic (x t))) (Cell.restrict s.monic (x J.center)) ≤
        gap (p.T.cell L x) (x J.center) := by
    refine (gap_mono_left (p.T.cell_restrict_le s.monic b) _).trans ?_
    rw [EBT.Cell.gap_eq, EBT.Cell.gap_eq]
    exact ENNReal.toReal_mono (EBT.Cell.finite _ _) (CForm.egap_restrict s.monic ..)
  linarith only [e, r]

lemma inf (hx : CellPaid J g x d) (hx' : CellPaid J g x' d') :
    CellPaid J g (fun t => x t ⊓ x' t)
      (d + d' + (J.source (fun t => rk (x t ⊔ x' t)) - rk (x J.center ⊔ x' J.center))) := by
  intro p h
  obtain ⟨b,e⟩ := hx p h
  obtain ⟨c,f⟩ := hx' p h
  have s := b.btInf c
  refine ⟨s, ?_⟩
  rw [reverse p s]
  rw [reverse p b] at e
  rw [reverse p c] at f
  have k := le_inf ((p.T.cell L).mono s b (fun _ => inf_le_left))
    ((p.T.cell L).mono s c (fun _ => inf_le_right))
  have r := (gap_mono_left k (x J.center ⊓ x' J.center)).trans (gap_inf₂ ..)
  have z := J.source.congr (fun t => rk_sup_add_rk_inf (x t) (x' t))
  rw [Mean.add, Mean.add] at z
  linarith only [e, f, r, z, rk_sup_add_rk_inf (x J.center) (x' J.center)]

variable [NatTransferWorks.{u,v}]

lemma rank (hx : CellPaid J g x d) (hg : Joint J (FB.system C) g) :
    rk (x J.center) ≤ J.source (fun t => rk (x t)) + d := by
  obtain ⟨p,h⟩ := hg.panel
  obtain ⟨b,e⟩ := hx p h
  rw [reverse p b] at e
  linarith only [e, gap_nonneg (p.T.cell L x) (x J.center)]

lemma nonneg (hx : CellPaid J g x d) (hg : Joint J (FB.system C) g) : 0 ≤ d :=
  hg.panel.elim fun p h => (gap_nonneg ..).trans (hx p h).2

end CellPaid
end Rack
end OAI.NumberTheory.Langlands
