/- OAI.NumberTheory.EllipticRank changes: replaced previous wall sums argument with crossing. -/
module
public import OAI.NumberTheory.EllipticRank.Oscillator.Jewel
public import OAI.NumberTheory.EllipticRank.Oscillator.Outrigger
public import OAI.NumberTheory.EllipticRank.Oscillator.Crossing

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096

open Butterfly

variable (z : Archive)

theorem hit_crossing {s t : Slot} (a : s.Good z.main.u) (b : t.Good z.main.u)
    {p} (h : p ∈ z.main.hits s t) :
    (z.rigAt a).Crossing (z.rigAt b) (z.main.poolLowCut h) (z.main.poolHighCut h) := by
  obtain ⟨q,f,g⟩ := z.main.prism_pair h a b
  exact ⟨f.gentle,g.gentle,
    fun i => by rw [z.rig_mask,z.rig_mask]; exact ⟨_,f.sync _,g.sync _⟩,
    fun i => by rw [z.rig_lane,z.rig_lane]; exact ⟨_,f.perm _,g.perm _⟩⟩

variable [z.main.C.FullStock]

/-- Get low paving agreeing through the hits. -/
theorem shared_pool (H : z.craft z.mastHigh) (a : z.Afloat _ H)
    {s} (l : Low s) :
    ∃ F : z.craft (z.mastLow l), z.Afloat _ F ∧
      z.main.poolLow s hiSlot (z.armada _ F) =
        z.main.poolHigh s hiSlot (z.armada _ H) := by
  obtain ⟨F,b,w⟩ := z.lower H a l
  refine ⟨F,b,?_⟩
  rw [z.main.poolLow_eq,z.main.poolHigh_eq]
  congr 1
  exact funext fun j => by
    have g := z.main.mem_hits_ival j
    refine (z.hit_crossing (z.mastLow l) z.mastHigh g).agree (z.win ..) (z.win ..) (fun i => ?_)

    let x := z.mouth (z.marina.send i)
    obtain ⟨U,u,e,d⟩ := w x
    change z.main.poolLowCut g (F.val.val x) = z.main.poolHighCut g (H.val.val x)
    rw [← e,← d,z.main.fine_hit g u]

end OAI.NumberTheory.RankCircuits.Archive
