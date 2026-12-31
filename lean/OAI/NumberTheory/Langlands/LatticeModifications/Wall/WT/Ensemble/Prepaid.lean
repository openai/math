module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Ensemble.Setlist

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.WT.Ensemble
open Lab AG Space _root_.Filter Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]
  {d : Dial S σ} {b : B.ChartBook τ}
  {i : R.I} {j a : ℕ} {ι : Type}
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  [ChowPointAPI R.k] [ProperCancel (Space R.k)]

open Lamp

variable {q : Years S a A.floor} {c : (daily A d i q).cells}
  {α} {r : (daily A d i q).Recipe j α c}
  {e : ι → (S.profile i).Aux → ℕ} {x : ι → Input S i a} {D : Finset ι}
  {f : Chord A σ B τ} {p : Freight (A.alcove d) b f}

set_option backward.isDefEq.respectTransparency.types false in
/-- As in Channel.prepared: use any chosen earlier house in a new comparison,
even with the earlier rig fixed. For `audit`, choose allowance by `Paid.audit`
independently of later comparisons. -/
theorem prepared (ch : ∀ e, Channel p i j e)
    {P : A.D.Batch} {k v} {l : Allowance j}
    (audit : ∀ᶠ Z : A.Rig in atTop, ∀ {z : (A.alcove d).shelf.Active Z}
      (t : r.offer.House P k v _ z),
      Invoice P k l z 1 (fun c => amount A d j e x D (P.step c)) (fun n => (t n).load))
    {X} (z : (A.alcove d).shelf.Active X) :
    ∀ᶠ Y : B.Rig in atTop, ∀ {y : b.shelf.Active Y}
      (w : Freighter f z y), p.ships w →
      ∀ t : r.offer.House P k v _ z,
        Invoice P k l y (rx f.width 1)
          (fun c => amountSent p j e x D (P.step c))
          (fun n => w.hom.script (t n).load) := by
  have h := ch 0
  have := h.sa.ample
  obtain ⟨X',z',u₁,u₂,u₃⟩ := (h.sa.active.and ((h.sa.reserved z).and
    (audit.and (reaudit P e x D ch).curry))).exists
  obtain ⟨r,hr⟩ := u₁ z'
  filter_upwards [h.pg.launch z',u₃] with Y launch carry y w hw t
  obtain ⟨s,hs⟩ := launch y
  have inv := carry s hs (u₂ (fun n => (t n).lift r hr))
  rw [h.pg.unique hw (h.pg.pre hr hs)]
  simp_rw [Quote.Leg.script_after]
  simpa only [Function.comp_def,Dock.load_lift] using inv

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Ensemble
