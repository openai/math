module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Plenty
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Load

/-!
Clinic activation on open tickets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Supply PIT Filter KH

variable {I : Type} {U : UFrame I} {d : Deck U}
  {f : Face} {x : Qty} {A : I → Tokens} {q b : ℚ}


open scoped _root_.Topology in
lemma openYear (v : d.Valid) (h : Load d f x A) (q0 : 0 ≤ q)
    (l : XP.Live f q x b) :
    OpenYear d f q b (glyph d A) := by
  have w := h.pay_width v
  constructor
  · let s (x : Qty) : ℝ := ↑(∑ c ∈ f, x c)
    have c : Continuous s := by fun_prop
    have t := (c.tendsto _).comp w.tendsto
    refine ⟨s x + 1,?_⟩
    filter_upwards [t.eventually_le_const (lt_add_one _), h.receipts v] with i le r
    rw [r.cash,Badges.forget_withZoom,qty_eq _ r.on.face]
    exact le
  · filter_upwards [h.receipts v] with i r
    exact ⟨_,_,r.paid,r.on,r.mild,r.live q0 l⟩


variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {D : Daylight S} {H : Legend.Patch l}

lemma Balm.moving (h : Balm o l D) : Moving o D H := by
  intro _ a _ _ _ _ _ _ _ _ _ cam _ b _ _ t l p
  have y := openYear cam.under.valid t.load (cam.sound.pos _).le l
  exact ⟨y.serial p,fun _ c => Sprig.ready h cam y p c⟩

lemma Clinic.abundant (h : Clinic o D H) : Abundant o D H := by
  intro _ a _ _ _ _ _ _ _ _ _ cam _ s cut _ b _ _ t l p k w
  have y := openYear cam.under.valid t.load (cam.sound.pos _).le l
  exact ⟨plentiful h cam cut y p w,fun v le =>
    capturing h cam cut y p w v le⟩

theorem Clinic.issue (h : Clinic o D H) (balm : Balm o l D) (up : FinUp D o l) :
    Oriel o D H ∧ Moving o D H ∧ Bonded o D H :=
  ⟨oriel up h.temperate h.abundant balm.moving, balm.moving, bonded up h.temperate⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
