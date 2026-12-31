module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleAudit

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

/-!
An invoice may be prepared at a fixed earlier rig and is
still usable for computing shipments in future comparisons,
even without knowing those comparisons when the invoice is issued.
-/

namespace Wall.WT
open Lab AG Space _root_.Filter Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]
  {d : Dial S σ} {b : B.ChartBook τ}
  {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
  {a : ℕ} {W : Input S i a} {u : Plan A d i j e W}
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  {f : Chord A σ B τ} {p : Freight (A.alcove d) b f}
  [ChowPointAPI R.k] [ProperCancel (Space R.k)]

set_option backward.isDefEq.respectTransparency.types false in
/-- Using any chosen earlier house in a new comparison,
even with the earlier rig fixed. -/
theorem Channel.prepared (h : Channel p i j e)
    {P : A.D.Batch} {k v} (m : u.offer.Menu P k v)
    {l : Allowance j} (a : l.Applies u)
    {X} (x : (A.alcove d).shelf.Active X) :
    ∀ᶠ Y : B.Rig in atTop, ∀ {y : b.shelf.Active Y}
      (w : Freighter f x y), p.ships w →
      ∀ t : u.offer.House P k v _ x,
        Invoice P k l y (rx f.width 1)
          (fun c => shipped p i j e (MarkCH.inject A.D.stepRep W (P.step c)))
          (fun n => w.hom.script (t n).load) := by

  have := h.sa.ample
  obtain ⟨X',x',u₁,u₂,u₃⟩ := (h.sa.active.and ((h.sa.reserved x).and
    ((h.compact.house_invoice h.sa a m).and (h.reaudit P W).curry))).exists
  obtain ⟨r,hr⟩ := u₁ x'
  filter_upwards [h.pg.launch x',u₃] with Y launch carry y w hw t
  obtain ⟨s,hs⟩ := launch y
  have inv := carry s hs (u₂ (fun n => (t n).lift r hr))
  rw [h.pg.unique hw (h.pg.pre hr hs)]
  simp_rw [Quote.Leg.script_after]
  simpa only [Function.comp_def,Dock.load_lift] using inv

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
