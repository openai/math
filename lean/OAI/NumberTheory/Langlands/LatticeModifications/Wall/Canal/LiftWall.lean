module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.RunWall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.OarWall
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Fair.Squeeze
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Hears

/-!
# # Exchange master assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Ordnance Lamp Filter

variable {R : Roster}
  [ChowBM R.k] [Biv (Space R.k)] [ReelBase R] [ReelLegend R]
  [Subsingleton R.I]
  [SmithAPI R] [VNearAPI R.k] [ChartedAPI R.k] [PlateauAPI R]
  [Counter.TunnelAPI R.toGround] [ClearSky R] [∀ S : Shape R, Clamber S]
  [ScanAPI R] [ScreenAPI R] [Gather R]
  [GlowAPI R] [DarkAPI R] [ColorAPI R] [Clutch R] [Quenched R]
  [Crossing R.p R.k R.n R.E] [ChowCharge R.k] [ReelFace R] [SageExchange R]

variable (R) in
theorem wallways : Wallways R where
  narrow := wall_narrow
  passage := by
    intro S r hot A B a b m exactness o z F ok t σ τ ρ _ _ _ dA dB E g f peak
    let w := wall r A.T
    let ch := r.swingChord A B f
    have locks {n k} (s : r.Roll A F.M (mate A B) k n)
        (h : s.Fair F) (run : Runs w.current s.arch) :
        Locks E dB ch w.current w.dot s.arch :=
      ⟨h.polarized,h.loose,h.pinches ok a.body peak,s.hears ok h exactness id,
        h.holds exactness,run⟩
    have get (Y : (mate A B).Rig) :
        ∀ᶠ n in atTop, ∀ k (s : r.Roll A F.M (mate A B) k n),
          s.Fair F → Runs w.current s.arch →
            Conveys ((mate A B).alcove dB) E.chart ch w.current w.dot s.arch Y := by
      obtain ⟨a₀,packs⟩ := packets Y.cell.holds.valid a.portrait Y.r w.dot hot.i 0
      obtain ⟨q,lo,hi,pack⟩ := ((Eon.high_valid r.dst a₀).and
        ((Eon.high_valid S a₀).and (packs.filter_mono Eon.high_atTop))).exists
      have win := winch E dB ch w.current w.dot Y lo hi hot.i 0 a.body b.body w.paired
        (wall_narrow (B := mate A B) m z) (pack lo _ q hi le_rfl)
      filter_upwards [win] with n go
      intro k s h run
      exact go k s.arch (locks s h run) (arm_wall hot lo hi s h)
    refine ⟨⟨probed a.body, ?_, ?_⟩, get⟩
    · obtain ⟨_,s,h,run⟩ := (t 1 zero_lt_one).exists
      exact (locks s h run).flows
    · intro Y y
      obtain ⟨n,hn,pos⟩ := ((get Y).and (eventually_gt_atTop 0)).exists
      obtain ⟨k,s,h,run⟩ := (t n pos).exists
      filter_upwards [hn k s h run] with X hX
      intro x
      obtain ⟨l,hl⟩ := hX y x
      exact ⟨l,hl.meridian⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
