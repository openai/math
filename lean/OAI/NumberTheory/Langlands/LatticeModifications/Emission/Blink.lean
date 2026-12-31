module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.See
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Couplet
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.DayAbacus
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Calendar.Match.Crown

/-!
# Bare snapshots along air
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Probe
open Supply Lab

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records} {r : ℝ}

section

variable {σ : Type} [Fintype σ] {d : σ → ℕ}

/-- Rig fits for any valid abacus and capped viewer. -/
theorem Years.see_fits
    {a : Abacus (x.machine m) Idle (Line ℚ d)}
    {b : ℕ} (h : ((x.stage U).bill F m).Stocked b)
    (hc : (x.viewer m).Capped ((x.stage U).bill F m).edict)
    {t : Stencil σ F} (k : a.Valid ((x.stage U).bill F m) t r (.id _)) :
    (x.see U F m a).Fits := fun _ _ u =>
  hc _ (((k.loaded h.toSetup).lit u).valuable le_rfl h.basic.heading)

variable [DayLaw] [Bare.Hand]

lemma Years.Grown.see_fits
    (h : x.Grown U p s F m) {a : Abacus (x.machine m) Idle (Line ℚ d)}
    {t : Stencil σ F} (w : a.Valid ((x.stage U).bill F m) t r (.id _)) :
    (x.see U F m a).Fits :=
  let g := h.choose_spec
  Years.see_fits g.polished.toStocked g.clearView.capped w

namespace Shift.Snapshot

variable {t : Stencil σ F} (z : k.Snapshot F m n r d t)

lemma ok (h : k.Air p q s F m n r) : (x.see U F m z.src).Fits :=
  h.src.see_fits z.left

lemma ok' (h : k.Air p q s F m n r) : (y.see V F n z.tgt).Fits :=
  h.tgt.see_fits z.right

end Shift.Snapshot

end

namespace Shift

variable {σ : Type} [Fintype σ]

structure Blink (k : Shift x b y) (p : x.Buttons) (q : y.Buttons) (F : Face)
    (m : S.Records) (n : T.Records) (L : Daylot σ) where
  src : x.Floatwheel p m L
  tgt : y.Floatwheel q n L
  left : src.Ready U F
  right : tgt.Ready V F
  grid : (k.projector F m n).Grid src.atlas tgt.atlas

namespace Couplet

lemma left (c : k.Couplet F m n r) :
    x.AtMark U m F 1 c.src :=
  ⟨c.src_mark,one_pos,c.src_scale⟩

lemma right (c : k.Couplet F m n r) (h : k.Air p q s F m n r) :
    y.AtMark V n F (1/r) c.tgt :=
  ⟨c.tgt_mark,one_div_pos.mpr h.rate.pos,c.tgt_scale⟩

end Couplet

variable {L : Daylot σ}

@[instance_reducible]
def Blink.snap [Forge.DialLaw] (z : k.Blink p q F m n L)
    (h : k.Air p q s F m n r) (c : k.Couplet F m n r) :
    k.Snapshot F m n r L.degree (L.stencil F) where
  src := ⟨c.src,z.src.ruler⟩
  tgt := ⟨c.tgt,z.tgt.ruler⟩
  left := z.left.valid h.src.choose_spec c.left
  right := z.right.valid h.tgt.choose_spec (c.right h)
  cue := c.cue
  cut := z.grid.cut

namespace Air

variable [PairMintLaw] (h : k.Air p q s F m n r)
include h

theorem blink (ok : L.Ok F s) :
    Nonempty (k.Blink p q F m n L) :=
  let ⟨a,b,v,w,g⟩ := h.matches_calendar.floatwheel h.ignited.stable.calendar
    h.ignited.replicate h.tgt.choose_spec h.src.choose_spec ok
  ⟨a,b,v,w,g⟩

theorem snapshot [Forge.DialLaw] (ok : L.Ok F s) :
    Nonempty (k.Snapshot F m n r L.degree (L.stencil F)) :=
  ⟨(h.blink ok).some.snap h h.couplet.some⟩

end Air
end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
