module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StartingPoint
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchBounds
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Twist
public import OAI.NumberTheory.Transcendence.Shared.ModCyc

/-!
# The formal wind rule

*Arithmetic estimates* H/§11. Winding is the coordinate change of Puiseux frames,
thus inverse monodromy.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
open VolumeComparison Puiseux CompositeHeights AnnularComparison Matrix
open scoped Alphabet

def windUnit (e : ℕ+) : (↥qbar)ˣ :=
  Units.mk0 _ (tateRoot_ne_zero e)

/-- Replace root variable by ζ · root variable. -/
def tint (e : ℕ+) (n : ℕ := 1) : Puiseux Bool qbar →+* Puiseux Bool qbar :=
  twist (fuse 1 (windUnit e ^ n))

def WindingLayout.LoopData.Wind [Digit] {V : Chapel} {I : Type} {a : Hour V I} {b : TestBlocks V}
    {t : Tent V} {L : WindingLayout b a} {e : ℕ+}
    (m : L.LoopData t e) : Prop :=
  ∀ (n : ℕ) (cold : Equiv.Perm L.C) {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ),
    let P := pm (Puiseux Bool qbar) (L.turn (L.winding cold ^ n) l v d)
    GeneralLinearGroup.map (tint e n) (m.u l v d) = P * m.u l v d * P⁻¹

def FormalWind : Prop :=
  ∀ [Digit] {V : Chapel} {I : Type} {a : Hour V I} {b : TestBlocks V}
    {t : Tent V} {L : WindingLayout b a} {e : ℕ+}
    (m : L.LoopData t e),
    (V.sheet = none ∨ t.normalize = true) →
    L.Ready m.kits t.normalize → m.Pinned →
    m.Wind ∧ ∀ j, (L.grip j).wind ^ e.val = 1

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
