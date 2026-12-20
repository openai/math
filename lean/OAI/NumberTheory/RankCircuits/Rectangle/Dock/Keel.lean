/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Fares

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
namespace Params
variable (z : Params)

/-- More generous guard scale than d, for clipped ballast. -/
def buoy := z.d.mid (Scale.of z.bar (by trop [z.r.below]))

@[trop_trigger Scale.v] lemma gaps_buoy : z.d < z.buoy ∧ (1 ≺ₐ[z.buoy.v] z.bar) := by
  unfold buoy; trop

@[trop_unfold] def Light (a : Mode) := z.buoy.Mod (z.load a.shift)

@[internal] def stow (a : Mode) := if |z.load a.shift| ≤ z.buoy.v then a else Mode.canon

lemma light_stow (a : Mode) : z.Light (z.stow a) := by
  unfold stow; split <;> trop

lemma stow_valid {a} (ha : z.Valid a) : z.stow a = a := ite_eq_left (by trop)

lemma load_sub_cast (x y : ℤˢ) :
    ((x-y : ℤˢ) : ℝˢ) = x - y := by standardize; simp

variable [PrismAPI] {p : HPrime}

@[internal] def drag (s) (p) (a) := z.debt (z.plain (p := p) s) (z.berth s a)

lemma drag_sub (s) (p) (a b) :
    z.drag s p b - z.drag s p a = z.debt (z.berth (p := p) s a) (z.berth s b) :=
  (sub_eq_of_eq_add' (z.debt_add (z.link_room ..) (z.link_berth ..)).symm)


lemma drag_mono {s a b} (h : z.berth (p := p) s a ≤ z.berth s b) :
    z.drag s p a ≤ z.drag s p b := by
  rw [←sub_nonneg,drag_sub]; exact z.debt_nonneg h

lemma drag_canon (s p) : z.drag s p .canon = 0 := z.debt_self _

variable {s : Slot} (hp : z.Has p) (hs : z.Live s)

include hp hs

lemma drag_twist (a) {e} (me : z.G.Mod (z.load e)) :
    z.drag s p a - z.drag s p (a.twist e) =ₐ[z.G.v] z.fare p e * s.nu := by
  rw [drag_sub,berth_twist]
  exact z.debt_ballast hp hs me a

lemma mod_drag {a} (h : z.Light a) : z.G.Mod (z.drag s p a) := by
  have aux {e} (m : z.G.Mod (z.load e)) : z.G.Mod (z.drag s p (Mode.canon.twist e)) := by
    trop [z.drag_twist hp hs .canon m,z.drag_canon s p]
  have lo := z.berth_low (p := p) s a
  have hi := z.berth_high (p := p) s a
  rw [plain,← berth_twist] at lo hi
  have := aux (e := a.shift) (by trop)
  have := aux (e := a.shift - z.fullBill s p) (by trop [load_sub_cast a.shift (z.fullBill s p), z.cast_fullBill s p, z.sepBill_le s p,z.ratioBill_load s])
  trop [z.drag_mono lo,z.drag_mono hi]


omit hp hs
open Classical

def wharf (s : Slot) (p : HPrime) (a : Mode) : z.G.R :=
  if h : z.Has p ∧ z.Live s then
    z.G.res' (z.drag s p (z.stow a)) (z.mod_drag h.1 h.2 (z.light_stow a))
  else 0

@[legal] lemma legal_wharf : Legal z.wharf := by unfold wharf; legal

include hp hs

lemma wharf_follows {a} (ha : z.Valid a) :
    z.drag s p a =ₐ[z.G.v] (z.wharf s p a).val := by
  rw [wharf,dite_eq_left ⟨hp,hs⟩,Scale.res',z.stow_valid ha]
  exact Scale.res_approx (z.mod_drag hp hs (by trop))

lemma wharf_canon : z.wharf s p .canon = 0 := by
  rtrop [z.wharf_follows hp hs z.valid_canon, z.drag_canon s p]

lemma wharf_sep :
    z.wharf s p .sep = z.G.res (s.t * s.nu * z.k.diff p / 2) :=
  (Scale.res_eq ((z.debt_sep hp hs).symm.trans (z.wharf_follows hp hs z.valid_sep))).symm

lemma wharf_twist {a e} (ha : z.Valid a) (me : z.d.Mod (z.load e)) :
    z.wharf s p (a.twist e) = z.wharf s p a - z.G.res (z.fare p e * s.nu) := by
  have h := z.drag_twist hp hs a (e := e) (by trop)
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
  exact Scale.res_eq (by rtrop [z.wharf_follows hp hs ha,z.wharf_follows hp hs (ha.twist me)])

end Params
end OAI.NumberTheory.RankCircuits.Square
