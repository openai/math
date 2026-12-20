/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Toll.Gilt
public import OAI.NumberTheory.RankCircuits.Weave.Settled

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
set_option synthInstance.maxSize 4096

variable {z : Station} {s : Slot}

namespace Square.Station

structure Unruffled (z : Station) (s : Slot) (F : (z.X s).Flag) : Prop where
  rad (t) : F.Via (z.rad s t) F
  scalar (c) : z.Cheap (z.scalar c) → F.Via (z.ver s (z.scalar c)) F

variable {F B : (z.X s).Flag}

namespace Unruffled

variable (h : z.Unruffled s F)
include h

lemma settled : z.Settled s z.u F where
  pieced t := by rw [(h.rad t).leak]; rtrop
  scalar c hc := by rw [(h.scalar c (by trop)).leak]; rtrop

lemma plus (k : z.Unruffled s B) : z.Unruffled s (F+B) where
  rad t := (h.rad t).plus (k.rad t)
  scalar c hc := (h.scalar c hc).plus (k.scalar c hc)

lemma scale (a ma) : z.Unruffled s (F.scale a ma) where
  rad t := (h.rad t).resize a ma
  scalar c hc := (h.scalar c hc).resize a ma

lemma move (hs : z.Live s) {A} (a : z.CheapB A)
    (u : (z.X s).Aut) (e : u.hom = z.br s A) :
    z.Unruffled s (u.move F) := by
  have g {f} (l : f.comp (z.br s A) = (z.br s A).comp f) (k : F.Via f F) :
      (u.move F).Via f (u.move F) := by
    intro x
    rw [Iso.cut_move]
    rw [e, ← Hom.image_comp, l, Hom.image_comp]
    exact Hom.image_mono _ (k x)
  exact ⟨fun t => g (z.rad_br hs a t) (h.rad t),
    fun c hc => g (z.br_scalar_comm hs hc a).symm (h.scalar c hc)⟩

end Unruffled

lemma rampX_unruffled (z : Station) (hs : z.Live s) :
    z.Unruffled s (z.rampX s) :=
  ⟨z.rampX_rad hs, fun _ => z.rampX_ver hs⟩

end Square.Station

namespace Pas.Hawser

variable {S : NSA.Obj.{0}} [HIdx S] (w : Hawser z S)

lemma striped_unruffled (hs : z.Live s)
    {F : (z.X s).Flag} {f} (h : (w.cold s).Striped f F) :
    z.Unruffled s F := by
  have g {m : (z.X s).End}
      (k : ∀ A, z.Cheap A → m.comp (z.ver s A) = (z.ver s A).comp m) :
      F.Via m F := by
    intro x
    rw [h x]
    let c := patch f x
    change m.image (z.ver s (w.map (zMask c))).range ≤ (z.ver s (w.map (zMask c))).range
    unfold Hom.range
    rw [← Hom.image_comp,k _ (w.cheap ((w.cold_covers hs).ok_mask c)),Hom.image_comp]
    exact Hom.image_mono _ le_top
  exact ⟨fun t => g (fun _ a => z.rad_ver hs a t),
    fun _ hc => g (fun _ a => (z.ver_scalar_comm hs hc a).symm)⟩

end Pas.Hawser
end OAI.NumberTheory.RankCircuits
