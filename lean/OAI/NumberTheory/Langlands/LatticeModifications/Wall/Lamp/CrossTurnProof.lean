module

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.CrossTurn
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Hearing
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.HaloExists

/-!
# CrossTurn adapter proof
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp

open _root_.CategoryTheory AG Space Ordnance

variable (R : Roster)
  [ChowBM R.k] [Biv (Space R.k)] [ReelBase R] [ReelLegend R]
  [Subsingleton R.I] [SleeveTurn R] [PlateauAPI R]

theorem crossTurn (plain : ∀ (S : Shape R) (l : ℕ), (Layer.plain S l).Valid) :
    CrossTurn R where
  turn := by
    intro S q a a' r lo i u v h le
    filter_upwards [SleeveTurn.turn r lo h le] with p h
    intro hi rise A B b b' tall m σ τ _ dA dB f incl
    let M := A.trivial (.plain S p.l)
    let P := m.aspect M rise
    have pay : r.Payload (rawLeft P) (rawRight P) := by
      have e := P.recipient.special.equivariant.together_trans (Layer.equivariant_spBase _)
      exact (m.aspect_payload M rise).congr rfl (e.pre P.spMap).arr
    refine h hi b b' tall (fun h => h) P
      (m.aspect_holds M rise (b.root _ (plain S p.l)).2)
      (m.aspect_pinches M rise NeZero.one_le incl)
      (m.aspect_hears M rise id) ?_ pay
    intro _ _ _ _ _ u b e
    obtain ⟨c,k⟩ := r.halo_exists b
    exact ⟨c,k,pay.low k u e⟩

end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
