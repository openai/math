module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Summer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen

/-!
# Raw inputs for unary XP assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open PIT Supply Keel Filter Cuisine Cube Sleeve
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I} {v : Viewer M}
variable {t : Stereo.Twin} {Z : Type}


structure Banked {D ι : Type} [AddCommGroup D] {p : Lamps M}
    (s : Station I) (d : Duplex p D) (g : Heading D ι) : Prop where
  valid : g.Valid s.F
  rates : d.Rates s g
  strict : d.Strict s

theorem Banked.peer [OpenWater]
    {D ι : Type} [AddCommGroup D] {p : Lamps M}
    {d : Duplex p D} {g : Heading D ι}
    (h : Banked s d g) (pad : s.pad = 0) (aboard : Aboard s p) :
    d.Peer s g :=
  aboard.sail.peer d g pad h.valid h.rates h.strict

abbrev Bright {p : Lamps M} (s : Station I) (a : ℚ) (k : ℚ → Bool → Plate p) :=
  Banked s (along s.F a k) (XP.head s.F a)

section
variable {p : Lamps M} {a b : ℚ} {k : ℚ → Bool → Plate p}

theorem bright
    (f : s.F.Nonempty) (pos : 0 < a)
    (rates : (along s.F a k).Rates s (XP.head s.F a))
    (stretch : (along s.F a k).Stretch s) :
    Bright s a k where
  valid := XP.head_valid f pos
  rates := rates
  strict x b h := (stretch x b h x h.white le_rfl).2

theorem dim (h : Bright s a k) (f : s.F.Nonempty) (pos : 0 < b) (le : b ≤ a) :
    Bright s b k := by
  have lift {x c} (hx : XP.Live s.F b x c) : XP.Live s.F a x c :=
    ⟨hx.white, hx.nonneg, hx.le.trans (mul_le_mul_of_nonneg_right le
      (Finset.sum_nonneg (fun i _ => hx.white.nonneg i)))⟩
  refine ⟨XP.head_valid f pos, ?_, fun x c hx => h.strict x c (lift hx)⟩
  exact {
    white := fun hx => hx.white
    zone := id
    low := fun hx => h.rates.low (lift hx)
    anti := fun hx hy => h.rates.anti (lift hx) (lift hy)
    kill := fun hx => h.rates.kill (lift hx)
    bounded := fun hx => h.rates.bounded (lift hx) }

end

variable [Serre.Available.{0}]

structure Studio (s : Station I) (v : Viewer M) : Prop where
  aboard : Aboard s v.lamp
  salad : ∃ vol, Calories s v.lamp vol ∧ Salad s v.lamp vol
  bare : Banked s (bareOffice s.F v).duo (bareHead s.F)

theorem Studio.facilities (h : Studio s v) (solo : M.SoloSlot s.U) :
    Facilities s v where
  wealth := h.aboard.toFoundation.wealth
  solo := solo
  calories := by
    obtain ⟨_, c, _⟩ := h.salad
    exact ⟨_, c⟩

theorem filmed [OpenWater] {u : Promoter v} (h : Studio u.s v)
    (b : Bright u.s u.aperture u.torches) :
    Filmed u := by
  have pad : u.s.pad = 0 := by obtain ⟨_, c, _⟩ := h.salad; exact c.pad
  exact {
    salad := h.salad
    adjusted := h.aboard.toAdjusted
    bare := ⟨h.bare.rates, h.bare.peer pad h.aboard⟩
    lit := ⟨b.rates, b.peer pad h.aboard⟩
    tight := fun hx => h.aboard.sail.tight (b.strict _ _ hx false)
  }

/-- Unary raw inputs at each hosting pair for an episode finale with XP. -/
structure Casts (s : Station I) (v : Viewer M) (k : Booth v) (z : Zoom t Z) : Prop where
  joint : Studio s v
  solo : M.SoloSlot s.U
  studio (a) : Studio (axis t s a) v
  bright (a) : Bright (axis t s a) (z.aperture a) (k a)

namespace Casts
variable {k : Booth v} {z : Zoom t Z} (h : Casts s v k z)

include h

theorem facilities : Facilities s v := h.joint.facilities h.solo

theorem side [OpenWater] (a) : Filmed (z.promoter s k a) :=
  filmed (h.studio a) (h.bright a)

end Casts

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
