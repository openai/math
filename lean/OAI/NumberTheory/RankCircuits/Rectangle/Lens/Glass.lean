/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Depth
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Measure
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Course

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

@[internal] abbrev Hinge (s t : Slot) (p k) := z.Pairing s t p k

@[internal] abbrev LensOnAir (s t : Slot) (p) := ∃ k, z.Hinge s t p k

@[legal] lemma legal_LensOnAir : Legal z.LensOnAir := by
  have e : z.LensOnAir = fun s t p =>
      z.Live s ∧ z.Live t ∧ z.Has p ∧
      ★[a := s.a, b := s.b, c := t.a, d := t.b, n := p.num]
        (∃ k : ℕ, 0 < k ∧ c = n^k * a ∧ d = n^k * b) := by
    funext s t p
    simp only [LensOnAir, Hinge, Pairing, exists_and_left]
    apply propext; standardize; rfl
  rw [e]
  legal

@[internal] abbrev rimLens (s t : Slot) : z.soil p :=
  z.stroke 2 ◃ z.joint s t

@[internal] abbrev ovalLens (s t : Slot) : z.soil p :=
  z.stroke 2 ◃ z.freejoint s t

lemma rim_swap (s t) : z.rimLens (p := p) s t = z.rimLens t s := by
  rw [rimLens,z.joint_swap]

lemma oval_swap (s t) : z.ovalLens (p := p) s t = z.ovalLens t s := by
  rw [ovalLens,z.freejoint_swap]

open HX

/-- Lens by joint discrepancy: interval between `joint` and
`freejoint` after common stroke. -/
def glass (s t : Slot) (p : HPrime) : z.Stage :=
  z.theater (z.rimLens (p := p) s t) (z.ovalLens s t)

@[legal] theorem legal_glass : Legal z.glass := by unfold glass; legal
variable {z} {s t : Slot} {k : ℕˢ}

lemma Hinge.air (h : z.Hinge s t p k) : z.LensOnAir s t p := ⟨_,h⟩

lemma LensOnAir.glass (h : z.LensOnAir s t p) :
    Model (z.glass s t p) (z.rimLens (p := p) s t) (z.ovalLens s t) := by
  obtain ⟨_,h⟩ := h
  exact z.theater_model h.has (h.joint_sea (by norm_num))
    ((z.stroke 2).mono (z.joint_le ..)) h.stroke_roof

lemma LensOnAir.glass' (h : z.LensOnAir s t p) :
    Model (z.glass s t p) (z.rimLens (p := p) t s) (z.ovalLens t s) := by
  rw [rim_swap,oval_swap]
  exact h.glass

lemma Hinge.glass_dim (h : z.Hinge s t p k) :
    (z.glass s t p).dim = z.unit * z.G.res (s.t * t.nu * p.log) := by
  have l := h.air.glass.size
  rw [rimLens,ovalLens,Wind.vol] at l
  have := l.trans h.vol_joint
  rw [mul_comm,← div_eq_iff z.unit_pos.ne']
  rtrop

variable (z)

/-- Render a lens arrow from a pen. -/
def refract (s t r u : Slot) (p : HPrime) (a : z.Pen p) :
    (z.glass s t p).obj ⟶ₕ (z.glass r u p).obj :=
  render (z.LensOnAir s t p ∧ z.LensOnAir r u p) _ _ _ _ _ _ a
    (fun h _ => ⟨h.1.glass.fits,h.2.glass⟩)

@[legal] theorem legal_refract : Legal z.refract := by unfold refract; legal

variable {z}

lemma Hinge.refract {r u} {a : z.Pen p}
    (h : z.Hinge s t p k) (g : z.Hinge r u p k)
    (low : a.Sends (z.joint s t) (z.joint r u))
    (high : a.Sends (z.freejoint s t) (z.freejoint r u)) :
    Plot _ _ (z.refract s t r u p a)
      (z.rimLens s t) (z.ovalLens s t) (z.rimLens r u) (z.ovalLens r u) a :=
  plot_render ⟨h.air,g.air⟩ h.has ((Wind.sends ..).mpr low) ((Wind.sends ..).mpr high)

end Boat
end OAI.NumberTheory.RankCircuits.Square
