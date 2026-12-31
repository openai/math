module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sight.Latch
import OAI.NumberTheory.Langlands.LatticeModifications.Spark
import OAI.NumberTheory.Langlands.LatticeModifications.CatWords.SlotProduct

/-!
# Pair clean stamps across recorded widths
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter Almanac Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {g : Foundry B S} {s : g.Shop}
  [GenericKit.{0}] {o : Outpost B}
  {l : S.Scope o.p} {a : S.QuakeShape}

namespace Sight

structure Branch (z : Sight s o.sys) (x y : Tokens) : Prop where
  frame : z.Framed
  cat : CatWords x y z.A
  apart : Disjoint (z.side x).base.slots (z.side y).base.slots

variable {z : Sight s o.sys} {x y : Tokens}

lemma Branch.wallet (h : z.Branch x y) :
    CatWords (z.side x).base (z.side y).base z.base := by
  unfold base
  rw [(h.frame.side h.cat.left).plain.base,(h.frame.side h.cat.right).plain.base,h.frame.plain.base]
  exact h.cat.pay

lemma Branch.sound (h : z.Branch x y) : (z.crate x y).Sound := h.wallet.zoom_in _
lemma Branch.link (h : z.Branch x y) : z.Linked (z.side x) (z.side y) :=
  h.frame.linked h.sound h.apart

lemma Branch.fee (h : z.Branch x y) (T : Terrain l (fun _ => a)) :
    T.unit B.gears z.w = T.unit B.gears (z.side x).w * T.unit B.gears (z.side y).w := by
  simp only [w,Terrain.unit_withZoom]
  exact h.wallet.slot_unit _ _ _ _ h.apart

end Sight

namespace Actual

open CategoryTheory.Langlands

variable {I : Type} (z : Actual s o I)
  (U : UFrame I) (W : I → ℝ) (T : I → Terrain l (fun _ => a))

abbrev side (x : I → Tokens) : Actual s o I :=
  fun i => (z i).side (x i)

abbrev latch (p : z.Cut) : z.WheelCut := fun i => (z i).latch (p i)

abbrev earns (x y : I → Tokens) :=
  z.combo (z.side x) (z.side y)

abbrev Clear (p : z.Cut) := z.Clean U W (Films.fee z T) p

def Filmable : Prop := ∀ᶠ i in U.f, ∃ f : (z i).Film (W i), f.Exposed

def PayBasis (pmt : I → ℝ) : Prop :=
  ∀ᶠ i in U.f, pmt i = z.ribbon i * Films.fee z T i

variable {z U W T}

lemma PayBasis.pos {pmt} (h : z.PayBasis U T pmt) : ∀ᶠ i in U.f, 0 < pmt i :=
  h.mono fun _ e => e.symm ▸ mul_pos ((B.fuel S).ribbon_pos _) (Terrain.unit_pos ..)

lemma Filmable.expose (film : z.Filmable U W) (fr : ∀ᶠ i in U.f, (z i).Framed) :
    z.Exposed U W :=
  ⟨fr.mono fun _ f => f.calibrated, fr.mono fun _ f => f.on, film,
    fr.mono fun _ f => f.barrel_epic⟩

lemma Flush.clear {pmt p v} (h : z.Flush U pmt v p)
    (ex : z.Exposed U W) (pay : z.PayBasis U T pmt) : z.Clear U W T p :=
  h.clean ex pay (pay.pos.mono fun _ k => k.le)

variable {x y : I → Tokens} {f : z.Films W} {m : ℝ}

/-- Raw two-sided sale certificate, attached to its unary wheel stamps. -/
lemma Clear.pair {px : (z.side x).Cut} {py : (z.side y).Cut}
    (hx : (z.side x).Clear U W T px) (hy : (z.side y).Clear U W T py)
    (c : Cement S o) (br : ∀ᶠ i in U.f, (z i).Branch (x i) (y i))
    (pr : f.Primed U T m) :
    ∃ v : z.Domain,
      Cameras.Focus f.cameras U v (fun i => genRed (W i) (z.earns x y px py i)) ∧
      (∀ᶠ i in U.f, ∃ cat : CatWords (x i) (y i) (z i).A,
        v i = (z i).shot.toss
          ((z i).carry cat ((z.side x).latch px i) ⊔
            (z i).carry cat.symm ((z.side y).latch py i))) := by
  have t : z.Clear U W T (z.earns x y px py) :=
    hx.combo hy c (br.mono fun _ k => k.link) pr.pos
      (pr.rate.pos.mono fun _ p => p.le)
      (br.mono fun i k => k.fee (T i))
  refine ⟨_,t.focus pr (br.mono fun _ k => k.frame.calibrated),?_⟩
  filter_upwards [pr.exposed,br] with i ex b
  refine ⟨b.cat, ((z i).speak_eq _).trans ?_⟩
  exact congrArg _ (b.frame.latch_pair b.cat b.sound ex (px i) (py i))

end Actual
end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
