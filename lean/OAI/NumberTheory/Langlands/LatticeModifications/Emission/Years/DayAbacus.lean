module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Annual bare abacus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Emission.Years

open _root_.CategoryTheory Supply PIT Probe

variable {I : Type} {U : UFrame I} {K : Ac.{0}} [Tensor K] {S : Theme I}
variable {x : Years K S} {p : x.Buttons}
variable {m : S.Records} {F : Face} {s : ℕ → ℕ} {d : Deck U} {r : ℝ}
variable {t : Stamp (x.machine m)}

/-- Scaled payment at the station marker. -/
structure AtMark (x : Years K S) (U : UFrame I) (m : S.Records) (F : Face)
    (r : ℝ) (t : Stamp (x.machine m)) : Prop where
  mark : t.mark = m.mark F
  pos : 0 < r
  scaled : t.Scaled (m.station U F) r

theorem Age.atMark (a : x.Age U p s d F m) :
    x.AtMark U m F 1 (x.scenery.stamp m F) :=
  let v := (a.scenery.final a.decks).1
  ⟨rfl,one_pos, ⟨v.allowed,v.mark,v.spare,v.factor.isBoundedUnder_le⟩,v.factor⟩

theorem AtMark.fits (h : x.AtMark U m F r t) (a : x.Age U p s d F m)
    {roles : Roles I} {c : Batch (x.machine m).N}
    (w : Usage U m.kit F roles c.use) : t.Fits (m.station U F) c := by
  change (m.station U F).Before c.use (fun i => (t.mark i).word)
  rw [h.mark]
  exact (a.scenery.final a.decks).2 _ w.toAllowed w.spare

variable [Serre.Available.{0}]

theorem AtMark.placed {T : Type} [SmallCategory T]
    (h : x.AtMark U m F r t) (a : x.Age U p s d F m)
    {l : Ruler (x.machine m) Idle T}
    (hl : l.Accepts (x.edict m U F)) :
    (Abacus.mk t l).Placed ((x.stage U).bill F m) r (.id _) where
  pos := h.pos
  scaled := h.scaled
  packet i := by
    have ol : (x.edict m U F).loom.OK _ := hl i
    exact h.fits a ol.usage
  seed v := by
    change t.Fits _ (Batch.word v.1.val.w v.1.val.aux)
    apply h.fits a
    rw [Batch.use_word]
    exact v.1.property.usage

theorem Floatwheel.Ready.valid [Forge.DialLaw] {σ : Type} [Finite σ] {L : Daylot σ}
    {z : x.Floatwheel p m L} (g : z.Ready U F)
    (a : x.Age U p s d F m) (h : x.AtMark U m F r t) :
    (Abacus.mk t z.ruler).Valid ((x.stage U).bill F m) (L.stencil F) r (.id _) :=
  let c := g.calibrated a
  ⟨h.placed a c.accepts,c⟩

end Emission.Years

end OAI.NumberTheory.Langlands.LatticeModifications
