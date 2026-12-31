module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Compact
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Width

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall
open AG Filter Lab Setting Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]

namespace WT
open Lamp Mint

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {a : ℕ} {d : Dial S σ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ} {x : Input S i a}

open Space
variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]

variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    (a0 : (charged R).Good A) (hd : d.Valid)
include a0 hd

theorem compact (g : (A.alcove d).Scaffold) : Compact A d i j e := by
  have h := a0.room d hd i j e
  exact {
    cofinal := g.ample
    active := g.active
    grading := fun _ => h.tally_grade g
    high := h.tally_high g
    plans := by
      intro a x
      obtain ⟨_,u,_⟩ := h.supply x
      exact ⟨(Plan.paid_iff.mp u).choose⟩
    menus := fun p => Offer.exists_menu (h.fine p.paid)
    cooks := fun p _ _ _ m => m.serves (h.valid _ _ p.paid) g
    reads := by
      intro a x p P K v m c k rep
      have hp := h.valid _ _ p.paid
      rw [measure, h.tallies g x p.paid, m.printed_germ hp g (h.fine p.paid)] at rep
      filter_upwards [(ChartBook.in_season _).mp (Germ.coe_eq.mp rep.symm)] with Z r
      intro z u M
      exact (r _ _).trans (m.see hp u M c)
    rate := fun p => (h.valid _ _ p.paid).rate g (h.fine p.paid) p.recipe.issued
  }

/-- Polarization coherence of the compact measurements. -/
theorem compatible [PlateauAPI R] (b : A.Body) (ar : A.Armed)
    {D : Dial S τ} (hD : D.Valid)
    {f} (incl : d.Includes D f) :
    addWidths b hd incl ∘ₗ measure A d i j e = measure A D i j e :=
  a0.tally_dial b ar hd hD incl i j e

end WT
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
