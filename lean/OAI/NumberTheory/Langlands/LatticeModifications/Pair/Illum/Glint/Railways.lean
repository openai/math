module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Glint
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Bearing

/-! # Rails in daylight and at night -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

namespace Glint
open XP Probe

open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {a : ℚ} {t : XP.Narrow (f.years I)}
local notation "X₀" => f.bare U F m c
local notation "X₁" => f.paid U F m c t a

variable {p : (f.years I).Buttons} {s : ℕ → ℕ}
variable {x v : Qty} {w : ℚ}


omit [Serre.Available] in
lemma brighter (h : F.White v) {q : ℚ} (hq : 0 < q) : F.White (q • v) where
  supports i hi := by simp [h.supports i hi]
  nonneg i := mul_nonneg hq.le (h.nonneg i)
  positive _ hj := (h.positive _ hj).imp fun _ => mul_pos hq

variable [Forge.DialLaw]

lemma clear {d : Deck U} (h : (f.years I).Age U p s d F m)
    (hx : F.supports x) (hv : F.White v)
    {z : (f.years I).Floatwheel p m (lot F s v)} (r : z.Ready U F) :
    Spur.Pass X₀ z.ruler (base F v) none (park F x) x 0 v 0 :=
  ⟨r.calibrated h,bareBearing,hx,hv.supports,park_label ..,rfl,
    fun a => Forge.DialLaw.uses r h.basic a⟩

lemma days {d : Deck U} (h : (f.years I).Age U p s d F m) :
    Routes X₀ (F.light s) where
  scale hv _ := brighter hv
  head := F.plainHead_valid
  tracks := by
    intro x b v w hx hv
    rw [show b = 0 from Subsingleton.elim (α := Idle) ..,show w = 0 from
      Subsingleton.elim (α := Idle) ..]
    obtain ⟨z,r⟩ := (h.works (ok F h.nonempty hv s)).wheel h.basic
    exact ⟨(clear (c:=c) h hx hv r).track⟩


variable [Forge.WheelLaw] [GridLaw]

variable (g : t.Backed U F a m p s)
include g

lemma dark (b) (hx : F.supports x) (hv : F.White v)
    {u : Option F → Fee} (here : u none = ⟨v,w⟩)
    (there : ∀ i, u (some i) = colorless (F.rays i))
    {A : Option F → Forge ((f.years I).machine m)}
    {z : Forge.Wheel A} (r : t.Paid U F a u z) :
    Spur.Pass X₁ (offset b u z (X₁).fol.stamp).ruler
      (Fee.shifted F b u) none (park F x) x b v w :=
  ⟨r.offset_calibrated g b,paidBearing,hx,hv.supports,park_paid F there x b,
    congrArg (Fee.label F) here,fun h => Forge.DialLaw.uses r g.basic h⟩

omit g [Serre.Available] [Forge.WheelLaw] [Forge.DialLaw] [GridLaw] in
lemma rise (h : XP.Live F a v w) {q : ℚ} (hq : 0 < q) :
    XP.Live F a (q • v) (q • w) where
  white := brighter h.white hq
  nonneg := mul_nonneg hq.le h.nonneg
  le := by
    have w := mul_le_mul_of_nonneg_left h.le hq.le
    simp only [smul_eq_mul, XP.cap,Pi.smul_apply,← Finset.mul_sum]
    rwa [mul_left_comm]

variable [Service]

lemma nights : Routes X₁ (F.light s) where
  scale hv _ := rise hv
  head := g.basic.heading
  tracks := by
    intro x b v w hx hv
    let u := duo (colorless ∘ F.rays) ⟨v,w⟩
    have live (i) : (u i).Live F a := by
      cases i with
      | none => exact hv
      | some i =>
        exact colorless_live
          (Torches.white_unary (F.sun_rays i) g.choose_spec.lit.unary) g.choose_spec.lit.pos
    obtain ⟨_,r⟩ := g.wheel live
    exact ⟨(dark (c:=c) g b hx (live none).white rfl (fun _ => rfl) r).track⟩

end Glint

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
