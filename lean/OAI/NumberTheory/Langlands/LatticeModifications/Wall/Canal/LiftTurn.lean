module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.RunTurn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.OarTurn

/-!
# # Rotation master assembly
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
  [ReelTurn R]

variable (R) in
theorem wheelways (plain : ∀ (S : Shape R) (k : ℕ), (Layer.plain S k).Valid) :
    Wheelways R where
  narrow := wheel_narrow
  runs := wheel_runs
  passage := by
    intro S r i u v h A B a b m σ τ _ _ dA dB f incl
    let w := wheel r
    let g := r.rollChord A B f
    let E := A.chamber dA
    let M := fun k => A.trivial (.plain S k)
    have locks (n k : ℕ) (pos : 1 ≤ n) (le : (n : ℕ∞) ≤ k) :
        Locks E dB g w.current w.dot (m.aspect (M k) le) := by
      obtain ⟨pol,loose⟩ := a.body.root _ (plain S k)
      exact ⟨pol.toPolarized, loose, m.aspect_pinches _ le pos incl,
        m.aspect_hears _ _ id, m.aspect_holds _ _ loose, wheel_runs ..⟩
    have get (Y : (mate A B).Rig) :
        ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (le : (n : ℕ∞) ≤ k),
          Conveys ((mate A B).alcove dB) E.chart g w.current w.dot
            (m.aspect (M k) le) Y := by
      obtain ⟨a₀,packs⟩ :=
        packets Y.cell.holds.valid a.portrait Y.r w.dot i (-(v.map Step.charge).sum)
      obtain ⟨q,lo,pack⟩ := ((Eon.high_valid r.dst a₀).and (packs.filter_mono Eon.high_atTop)).exists
      obtain ⟨p,hi,qp,arm⟩ := ((Eon.high_valid S (v.length + a₀)).and ((Eon.high_ge q).and
        ((arm_turn m lo h le_rfl).filter_mono Eon.high_atTop))).exists
      have win := winch E dB g w.current w.dot Y lo hi i _ a.body b.body w.paired
        (wheel_narrow m.mild _) (pack lo _ p hi (Eon.Raised.t qp))
      filter_upwards [win, eventually_ge_atTop 1, eventually_ge_atTop p.l]
        with n go pos large
      intro k le
      have big : (p.l : ℕ∞) ≤ n := by exact_mod_cast large
      exact go k _ (locks n k pos le)
        (arm (Eon.l_le qp) hi n k (M k) le (big.trans le))
    refine ⟨⟨probed a.body, (locks 1 1 le_rfl le_rfl).flows, ?_⟩, get⟩
    intro Y y
    obtain ⟨n,hn⟩ := (get Y).exists
    filter_upwards [hn n le_rfl] with X hX
    intro x
    obtain ⟨k,hk⟩ := hX y x
    exact ⟨k,hk.meridian⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
