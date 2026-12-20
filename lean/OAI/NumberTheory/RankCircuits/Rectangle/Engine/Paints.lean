/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.MarksRoll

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

/-- The action of f outputs germ colors represented by rod r mod N.
Strong: all pin representatives of inputs and outputs. -/
def Paints (X Y : z.Stage) (f : X.obj ⟶ₕ Y.obj) (N : z.soil p) (r : z.Pen p) :=
  ∀ ⦃o⦄ ⦃x y : z.Bit o⦄ ⦃hx : x ∈ₕ X.num⦄ ⦃hy : y ∈ₕ Y.num⦄,
    f (X.view x hx) = Y.view y hy →
    Tint N (r.paint (z.dyeHot p x)) (z.dyeHot p y)

variable {f g : X.obj ⟶ₕ Y.obj} {r s : z.Pen p}

lemma Stage.rep (X : z.Stage) (u : X.El o) :
    ∃ x h, u = X.view x h := by
  induction u using El.ind; exact ⟨_,_,rfl⟩

namespace Paints
variable (h : Paints X Y f N r)
include h

lemma mono (l : N ≤ P) : Paints X Y f P r :=
  fun _ _ _ _ _ e => (h e).mono l

lemma iff (target : Fits Y N P) (hx : x ∈ₕ X.num) (hy : y ∈ₕ Y.num) :
    f (X.view x hx) = Y.view y hy ↔ Tint N (r.paint (z.dyeHot p x)) (z.dyeHot p y) := by
  refine ⟨fun e => h e, fun t => ?_⟩
  obtain ⟨w,hw,e⟩ := Y.rep (f (X.view x hx))
  rw [e]; exact (target.tint _ _).mp ((h e).symm.trans t)

lemma eq (k : Paints X Y g N r) (target : Fits Y N P) : f = g := by
  ext u; obtain ⟨x,hx,rfl⟩ := X.rep u
  obtain ⟨y,hy,e⟩ := Y.rep (g (X.view x hx))
  exact ((h.iff target _ _).mpr (k e)).trans e.symm

lemma congr (source : Fits X K L) (agree : (r-s).Sends L N) : Paints X Y f N s := by
  intro _ x y hx hy e
  have t := agree.hue (source.hue hx)
  rw [Rod.sub_paint] at t
  exact (Tint.symm t).trans (h e)

lemma after {g : Z.obj ⟶ₕ X.obj} (k : Paints Z X g K s) (send : r.Sends K N) :
    Paints Z Y (f.comp g) N (r.comp s) := by
  intro _ x y hx hy e; rw [Rod.comp_paint]
  obtain ⟨w,hw,eg⟩ := X.rep (g (Z.view x hx))
  rw [Hom.comp_apply] at e
  exact (send.tint (k eg)).trans (h (show f (X.view w hw) = Y.view y hy from eg ▸ e))

lemma preimage {V} (m : Marks Y V M) (l : N ≤ M) :
    Marks X (f.preimage V) (r.pull M) := by
  intro _ x hx
  obtain ⟨y,hy,e⟩ := Y.rep (f (X.view x hx))
  rw [f.mem_preimage,e,m hy,hue_pull, ((h e).mono l).iff]

lemma ker (target : Fits Y N P) : Marks X f.ker (r.pull N) :=
  h.preimage target.marks_bot le_rfl

lemma image {U} (source : Model X K L) (target : Model Y N P)
    (m : Marks X U M) (l : K ≤ M) (u : M ≤ L)
    (low : r.Sends K N) (high : r.Sends M P) :
    Marks Y (f.image U) (N ⊔ r.send M) :=
  source.mark_image target m l u low high
    (fun W _ w a => ⟨_,h.preimage w a,f.leak_image U W⟩)

lemma range (source : Model X K L) (target : Model Y N P)
    (low : r.Sends K N) (high : r.Sends L P) :
    Marks Y f.range (N ⊔ r.send L) :=
  h.image source target source.marks_top source.le le_rfl low high

lemma add (k : Paints X Y g N s) (target : Fits Y N P) :
    Paints X Y (f+g) N (r+s) := by
  intro _ x y hx hy e
  obtain ⟨u,hu,eu⟩ := Y.rep (f (X.view x hx))
  obtain ⟨v,hv,ev⟩ := Y.rep (g (X.view x hx))
  rw [Hom.add_apply,eu,ev,add_view] at e
  rw [Rod.add_paint]
  exact ((h eu).add (k ev)).trans
    ((((z.dyeHot_add target.hp (target.master hu) (target.master hv)).mono target.low).symm).trans
      ((target.tint _ _).mpr e))

lemma sub (k : Paints X Y g N s) (target : Fits Y N P) :
    Paints X Y (f-g) N (r-s) := by
  intro _ x y hx hy e
  obtain ⟨u,hu,eu⟩ := Y.rep (f (X.view x hx))
  obtain ⟨v,hv,ev⟩ := Y.rep (g (X.view x hx))
  rw [Hom.sub_apply,eu,ev,sub_view] at e
  rw [Rod.sub_paint]
  exact ((h eu).sub (k ev)).trans
    ((((z.dyeHot_sub target.hp (target.master hu) (target.master hv)).mono target.low).symm).trans
      ((target.tint _ _).mpr e))

end Paints

lemma Fits.paints_zero (target : Fits Y N P) (X : z.Stage) :
    Paints X Y 0 N 0 := by
  intro _ x y hx hy e
  rw [Rod.zero_paint]; rw [Hom.zero_apply, ← view_zero] at e
  exact (((z.dyeHot_zero target.hp).mono target.low).symm).trans ((target.tint _ _).mpr e)

lemma Fits.paints_id (h : Fits X K L) :
    Paints X X (Hom.id _) K .id := by
  intro _ x y hx hy e
  rw [Rod.id_paint]; rw [Hom.id_apply] at e
  exact (h.tint _ _).mpr e

lemma Paints.surj (h : Paints X Y f N r)
    (source : Model X K L) (target : Model Y N P)
    (low : r.Sends K N) (high : r.Sends L P) (surj : P ≤ N ⊔ r.send L) :
    f.Surjective := by
  rw [← Hom.range_eq_top_iff]
  exact top_unique (target.marks_top.le (h.range source target low high) surj)

lemma Paints.maps (h : Paints X Y f N r)
    {U V} (m : Marks X U M) (n : Marks Y V P) (l : N ≤ P)
    (send : r.Sends M P) :
    f.image U ≤ V :=
  f.image_le.mpr (m.le (h.preimage n l) send.pull)

-- From Deck.Ink
variable {g' : Y.obj ⟶ₕ Z.obj}
lemma Paints.comp (h : Paints Y Z g' M r) (k : Paints X Y f K s) (send : r.Sends K M) :
    Paints X Z (g'.comp f) M (r*s) := h.after k send

lemma Paints.eq_of (h : Paints X Y f M r) (k : Paints X Y g M s)
    (source : Fits X K L) (target : Fits Y M N) (agree : (r-s).Sends L M) :
    f = g := (h.congr source agree).eq k target

lemma Paints.eq_same (h : Paints X Y f M r) (k : Paints X Y g M s)
    (target : Fits Y M N) (agree : r = s) : f = g := h.eq (agree ▸ k) target

end Boat
end OAI.NumberTheory.RankCircuits.Square
