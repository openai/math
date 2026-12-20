/- Changed for OAI.NumberTheory.EllipticRank: geometric layer Station→Params -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Lock
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Match
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Berth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

def SplitJoint (s t : Stamp) := ∀ c : A.Chip, (c.room s).SplitJoint (c.room t)

/-- Joint lattice on product code. -/
def joint {I : Type} (s t : Stamp) : A.Land I :=
  fun c => lanes I ((c.room s).lock (c.room t))

def slit {I : Type} (s t : Stamp) : A.Land I :=
  fun c => lanes I ((c.room s).slit (c.room t))

attribute [lane_reduce] joint slit

lemma LensMatch.split {s t k} (h : A.LensMatch s t k) : A.SplitJoint s t := by
  intro c
  by_cases l : c.Lit t
  · exact Cabin.split_of (h.lt l)
  · exact Cabin.split_off (h.off l).1 (h.off l).2

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

@[internal] def SplitJoint (s t : Slot) (p : HPrime) :=
  ★[A := z.atlas p](A.SplitJoint s t)

@[internal] def joint (s t : Slot) : z.soil p := ★[A := z.atlas p](A.joint s t)

@[internal] def slit (s t : Slot) : z.soil p := ★[A := z.atlas p](A.slit s t)

/-- Lattice allowing independent fitting. -/
@[internal] abbrev freejoint (s t : Slot) : z.soil p := z.plain s ⊓ z.plain t

lemma joint_swap (s t) : z.joint (p := p) s t = z.joint t s := by
  astd; funext; unfold Atlas.joint; rw [Cabin.lock_swap]

lemma freejoint_swap (s t) : z.freejoint (p := p) s t = z.freejoint t s := inf_comm _ _

lemma joint_le (s t) : z.joint (p := p) s t ≤ z.freejoint s t := by
  astd; intro c; simp only [lane_reduce]; exact c.P.lat_double ..

lemma joint_plain (s t) : z.joint (p := p) s t ≤ z.plain s :=
  (z.joint_le s t).trans inf_le_left

lemma earth_joint (s t) : z.earth (p := p) ≤ z.joint s t := by
  astd; intro c; exact lanes_mono _ (c.P.O_lat _)

lemma slit_le (s t) : z.slit (p := p) s t ≤ z.plain s := by
  astd; intro c; simp only [lane_reduce]; exact c.P.cut_lat ..

lemma ghost_slit (s t) : z.ghost (p := p) s ≤ z.slit s t := by
  astd; intro c; exact lanes_mono _ (c.P.on_cut ..)

variable {z} {s t : Slot}

lemma Pairing.split {k} (h : z.Pairing s t p k) : z.SplitJoint s t p := by
  have m := h.fit
  astd with m; exact Atlas.LensMatch.split _ m

namespace SplitJoint
variable (h : z.SplitJoint s t p)
include h

lemma swap : z.SplitJoint t s p := by
  astd with h; intro c; exact Fork.symm (h c)

lemma joint_eq : z.joint (p := p) s t = z.earth ⊔ (z.ghost s ⊓ z.ghost t) := by
  astd with h; funext c; simp only [lane_reduce]
  have e : c.P.I ((c.room s).code * (c.room t).code) =
      (c.room s).ghost ⊓ (c.room t).ghost :=
    le_antisymm
      (le_inf (c.P.I_mono (dvd_mul_right ..)) (c.P.I_mono (dvd_mul_left ..)))
      (fun _ a => c.P.mem_I.mpr (Fork.combine_zero (h c)
        (c.P.mem_I.mp a.1) (c.P.mem_I.mp a.2)))
  rw [← e]
  rfl

lemma ghost_joint (u : z.Wind p) :
    z.ghost s ⊓ z.ghost t ≤ u ◃ z.joint s t := by
  rw [h.joint_eq,Wind.sup,Wind.inf,z.ghost_wind,z.ghost_wind]
  exact le_sup_right

lemma joint_roof (u : z.Wind p) :
    z.joint s t ≤ u ◃ z.joint s t ⊔ z.earth :=
  le_trans (le_of_eq h.joint_eq)
    (sup_le le_sup_right ((h.ghost_joint u).trans le_sup_left))

lemma sends_joint {r : z.Pen p} (m : r.Sends z.earth z.earth) :
    r.Sends (z.joint s t) (z.joint s t) := by
  rw [h.joint_eq]
  exact (m.to le_sup_left).sup ((((z.ghost_sends r s).on inf_le_left).inf
    ((z.ghost_sends r t).on inf_le_right)).to le_sup_right)

lemma joint_mono {a b} (l : a ≤ s) (m : b ≤ t) (g : z.SplitJoint a b p) :
    z.joint (p := p) s t ≤ z.joint a b := by
  rw [h.joint_eq,g.joint_eq]
  exact sup_le_sup le_rfl (inf_le_inf (z.ghost_mono l) (z.ghost_mono m))

end SplitJoint

end Params
end OAI.NumberTheory.RankCircuits.Square
