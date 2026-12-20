/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.HX.RollOps
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Marks

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

open HX.Obj
variable {o : Obs z.G} {x y : z.Bit o}
variable {z} {X Y Z : z.Stage} {K L M N P Q : z.soil p}

/-- Transfer image using leak. -/
lemma Model.mark_image (h : Model X K L) (g : Model Y P Q)
    {U : X.Sub} (m : Marks X U N) (l : K ≤ N) (u : N ≤ L)
    {V : Y.Sub} {r : z.Pen p} (low : r.Sends K P) (high : r.Sends N Q)
    (adj : ∀ W M, Marks Y W M → P ≤ M →
      ∃ B, Marks X B (r.pull M) ∧ V.leak W = U.leak B) :
    Marks Y V (P ⊔ r.send N) := by
  have law W M (mw : Marks Y W M) (a : P ≤ M) : ((V.leak W) / z.unit).val =ₐ[z.G.v] z.vol M (r.send N) := by
    obtain ⟨B,b,e⟩ := adj W M mw a
    rw [e, ← r.vol]
    exact h.leak m l u b ((low.to a).pull)
  refine g.mark_if le_sup_left (sup_le g.le high.send) ?_ ?_
  · have t := law _ (P ⊔ r.send N) (g.marks le_sup_left) le_sup_left
    rw [z.vol_zero le_sup_right] at t
    rw [← Sub.leak_eq_zero]; apply (div_eq_zero_iff.mp (show _ / z.unit = 0 by rtrop only [t])).resolve_right z.unit_pos.ne'
  · have t := law _ _ g.marks_bot le_rfl
    rw [Sub.leak_bot] at t
    rw [z.vol_sup]; rtrop only [t]

variable {d : z.Pulse p} {t : z.G.R} {U V : X.Sub}

lemma Fits.back (h : Fits X K L) (e : z.Plays d t)
    (m : Marks X U N) (l : z.sea ≤ N) :
    Marks X (U.back t) ((z.time d).pull N) := by
  intro o x hx
  rw [Sub.mem_back,El.view_roll,m _, ← z.dyeHot_truth h.hp l
    (Zone.roll_mem _ t (h.master hx)), z.hot_roll h.hp e l (h.master hx),
    z.dyeHot_truth h.hp (l.trans (z.time_sends d N).pull) (h.master hx)]

lemma Model.roll (h : Model X K L) (e : z.Plays d t)
    (m : Marks X U N) (l : K ≤ N) (r : N ≤ L) :
    Marks X (U.roll t) (K ⊔ (z.time d).send N) :=
  h.mark_image h m l r (z.time_sends d K) ((z.time_sends d N).to r)
    (fun W _ w a => ⟨_, h.back e w (h.low.trans a), U.leak_roll W t⟩)

lemma Model.rollIm (h : Model X K L) (e : z.Plays d t) :
    Marks X (X.obj.rollIm t) (K ⊔ (z.time d).send L) :=
  h.roll e h.marks_top h.le le_rfl

lemma Fits.rollIm_le (h : Fits X K L) (e : z.Plays d t)
    (m : Marks X U N) (l : z.sea ≤ N) (s : (z.time d).Sends L N) :
    X.obj.rollIm t ≤ U := by
  rw [← Sub.leak_eq_zero,HX.Obj.rollIm,Sub.leak_roll,Sub.leak_eq_zero]
  exact h.marks_top.le (h.back e m l) s.pull

end Boat
end OAI.NumberTheory.RankCircuits.Square
